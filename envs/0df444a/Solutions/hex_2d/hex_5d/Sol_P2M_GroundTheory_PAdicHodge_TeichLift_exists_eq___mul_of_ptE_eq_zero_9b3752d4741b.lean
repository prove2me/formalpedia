-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___mul_of_ptE_eq_zero_9b3752d4741b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:01:32.8015+00:00
-- url     : https://prove2.me/submissions/358d53b5-2aa6-452f-9ede-be70288b01f6

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Theorems.hex_b8.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {W : Γ} (hW : T.IsBddElt W) (h0 : T.ptE hξ W = 0) :
    ∃ Y : Γ, T.IsBddElt Y ∧ W = ξ * Y := by
  obtain ⟨d, hd0, hd1, hdW⟩ := hW
  have hr0 := T.ptRad_pos' hξ
  have hr1 := T.ptRad_lt_one' hξ
  have hWc := T.convergesAt_of_isBddElt ⟨d, hd0, hd1, hdW⟩ hr0 hr1
  have h1 := T.ptE_teich_mul hξ d W hWc
  rw [h0, mul_zero, T.ptE_int hξ hdW] at h1
  have h2 : T.toUntilt ξ ⟨T.teich d * W, hdW⟩ = 0 := by
    rw [← T.untiltNorm_eq_zero_iff hξ, ← norm_toUntiltField, h1, norm_zero]
  obtain ⟨B, hB, hBe⟩ := (T.toUntilt_eq_zero_iff).1 h2
  have hdinv : T.teich d⁻¹ * T.teich d = 1 := by rw [← T.teich_mul, inv_mul_cancel₀ hd0, T.teich_one]
  refine ⟨T.teich d⁻¹ * B, ⟨d, hd0, hd1, ?_⟩, ?_⟩
  · rw [← mul_assoc, mul_comm (T.teich d), hdinv, one_mul]; exact hB
  · have : W = T.teich d⁻¹ * (T.teich d * W) := by rw [← mul_assoc, hdinv, one_mul]
    rw [this]
    change T.teich d⁻¹ * (T.teich d * W) = ξ * (T.teich d⁻¹ * B)
    rw [show T.teich d * W = (ξ : Γ) * B from hBe]; ring
end GroundTheory.PAdicHodge.TeichLift
