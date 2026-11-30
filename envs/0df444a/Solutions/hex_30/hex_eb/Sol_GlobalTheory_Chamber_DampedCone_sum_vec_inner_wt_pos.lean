-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.sum_vec_inner_wt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:09.115464+00:00
-- url     : https://prove2.me/submissions/70a528fc-10fb-4222-bf8f-17f7976e6446

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_c8.hex_ef.Thm_GlobalTheory_Chamber_DampedCone_vec_inner_wt_pos
import Theorems.hex_66.hex_fd.Thm_GlobalTheory_Chamber_DampedCone_wt_inner_vec_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P Q : Finset (SV k)} (h : IsPar P) (e : Q ⊆ P) {u : SV k} (hu : u ∈ P \ Q) :
    0 < ⟪∑ v ∈ P, vec v, wt Q u⟫_ℝ := by
  rw [sum_inner]
  exact sum_pos' (fun v hv => real_inner_comm (vec v) _ ▸ wt_inner_vec_nonneg h e (mem_sdiff.1 hu).1 hv)
    ⟨u, (mem_sdiff.1 hu).1, vec_inner_wt_pos h e hu⟩
end GlobalTheory.Chamber.DampedCone
