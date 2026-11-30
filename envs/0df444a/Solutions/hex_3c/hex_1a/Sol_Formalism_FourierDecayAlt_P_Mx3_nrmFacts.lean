-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx3.nrmFacts
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:39:03.1681+00:00
-- url     : https://prove2.me/submissions/f48aa5a2-ce47-45ed-97dd-499026581b90

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Theorems.hex_1c.hex_3c.Thm_Formalism_FourierDecayAlt_P_Mx3_nrm_pos
import Theorems.hex_a3.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx3_nrm_down
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx3
namespace Formalism.FourierDecayAlt.P.Mx3
theorem _root_.solution : NrmFacts := by
  intro P hP l hl π
  have hl' := Finset.mem_Icc.1 hl
  refine ⟨fun π' hU => ⟨nrm_pos P hP l hl π π' hU, nrm_down P l hl π π' hU⟩, ?_, ?_⟩
  · intro h
    have ht := top P hP l hl π h
    unfold Nrm I.qpoly
    have : ∏ i ∈ Icc 1 P.k, ((-rho P π l - 1 + 1 / 2 + P.u i) * (-rho P π l - 1 + 1 / 2 + P.u' i)) = 0 := by
      apply Finset.prod_eq_zero (i := l) (Finset.mem_Icc.2 ⟨hl'.1, by omega⟩)
      rw [ht]; unfold Par.hi
      rcases min_choice (P.u l) (P.u' l) with h | h <;> rw [h] <;> ring
    rw [this]; simp
  · intro h
    have ht := bot P l hl π h
    unfold NrmDown I.qpoly
    have : ∏ i ∈ Icc 1 P.k, ((-rho P π l + 1 / 2 + P.u i) * (-rho P π l + 1 / 2 + P.u' i)) = 0 := by
      apply Finset.prod_eq_zero (i := l + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [ht]; unfold Par.lo
      rcases max_choice (P.u (l + 1)) (P.u' (l + 1)) with h | h <;> rw [h] <;> ring
    rw [this]; simp
end Formalism.FourierDecayAlt.P.Mx3
