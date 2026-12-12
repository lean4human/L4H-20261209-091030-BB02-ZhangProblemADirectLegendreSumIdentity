import Target
import ZhangCount

theorem wishpool_solution : wishpool_target_prop := by
  intro p hprime hp
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ZhangProof.identity p hp
