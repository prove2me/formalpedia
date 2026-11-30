-- Prove2me | solution 1 for GlobalTheory.ExponentialIntegralUnits.exists_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T15:11:31.229597+00:00
-- url     : https://prove2.me/submissions/356e5ccc-232c-4286-9ecf-39653b17feee

import Mathlib
import Definitions.hex_4f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsUnitIntegral
import Theorems.hex_bf.hex_bb.Thm_GlobalTheory_ExponentialIntegralUnits_hasDerivAt_primitive
import Theorems.hex_97.hex_28.Thm_GlobalTheory_ExponentialIntegralUnits_exists_isUnit_integral
import Theorems.hex_9c.hex_88.Thm_GlobalTheory_ExponentialIntegralUnits_mul_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NormedSpace Filter Topology
open GlobalTheory GlobalTheory.ExponentialIntegralUnits
universe u_1
variable {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
namespace GlobalTheory.ExponentialIntegralUnits
theorem _root_.solution (M : ℝ → 𝔸) (hc : Continuous M) (h0 : M 0 = 1)
    (hadd : ∀ s t : ℝ, M (s + t) = M s * M t) :
    ∃ X : 𝔸, ∀ t : ℝ, HasDerivAt M (M t * X) t := by
  obtain ⟨δ, hA⟩ := exists_isUnit_integral M hc h0
  have hAA : (∫ s in (0 : ℝ)..δ, M s) * ↑(hA.unit⁻¹) = 1 := hA.mul_val_inv
  refine ⟨(M δ - 1) * ↑(hA.unit⁻¹), fun t => ?_⟩
  have hM : ∀ u, M u = ((∫ s in (0 : ℝ)..(u + δ), M s) - ∫ s in (0 : ℝ)..u, M s) * ↑(hA.unit⁻¹) := fun u => by
    rw [← mul_integral M hc hadd u δ, mul_assoc, hAA, mul_one]
  have hP : HasDerivAt (fun u => ∫ s in (0 : ℝ)..(u + δ), M s) (M (t + δ)) t := by
    first
      | exact (hasDerivAt_primitive M hc (t + δ)).comp_add_const t δ
      | exact HasDerivAt.comp_add_const t δ (hasDerivAt_primitive M hc (t + δ))
  have hF := (hP.sub (hasDerivAt_primitive M hc t)).mul_const (↑(hA.unit⁻¹) : 𝔸)
  have hF' := hF.congr_of_eventuallyEq (Eventually.of_forall hM)
  refine hF'.congr_deriv ?_
  rw [hadd, ← mul_assoc, mul_sub, mul_one]
end GlobalTheory.ExponentialIntegralUnits
