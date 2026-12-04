-- Prove2me | solution 1 for PositivityTheory.CW.PageTheorem.sob_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:16.003392+00:00
-- url     : https://prove2.me/submissions/76484ea5-ca2e-4c6c-a950-1aa5184b4639

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
import Theorems.hex_ab.hex_8e.Thm_PositivityTheory_CW_PageTheorem_sob_add
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_TypeSum_sm_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace PositivityTheory.CW.PageTheorem
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : List (List (Mx n))) (hS : Words (lieSet ε) S) {a b c : H}
    (ha : Sm ε σ a) (hb : Sm ε σ b) (hc : Sm ε σ c) :
    sobNorm σ S (a - c) ≤ sobNorm σ S (a - b) + sobNorm σ S (b - c) := by
  have e : a - c = (a - b) + (b - c) := by abel
  rw [e]
  exact sob_add hσ S hS (sm_iff.2 ((smooth (Jm ε) σ).sub_mem (sm_iff.1 ha) (sm_iff.1 hb)))
    (sm_iff.2 ((smooth (Jm ε) σ).sub_mem (sm_iff.1 hb) (sm_iff.1 hc)))
end PositivityTheory.CW.PageTheorem
