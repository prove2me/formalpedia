-- Prove2me | solution 1 for GlobalTheory.SimBound.eq_of_valuations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:20.450552+00:00
-- url     : https://prove2.me/submissions/3fe630c9-7f52-4aa8-ba0c-c1876d490246

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_SimBound_eq_one_of_units
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound
namespace GlobalTheory.SimBound
theorem _root_.solution {p : ℕ} [Fact p.Prime] {s s₀ : ℚ} (hs : 0 < s) (hs₀ : 0 < s₀)
    (hw : ∀ w : AwayP p, Valued.v (algebraMap ℚ (w.1.adicCompletion ℚ) s) =
      Valued.v (algebraMap ℚ (w.1.adicCompletion ℚ) s₀))
    (hp : padicNorm p s = padicNorm p s₀) : s = s₀ := by
  have h := eq_one_of_units p (r := s * s₀⁻¹) (mul_pos hs (inv_pos.2 hs₀)) (fun w => by
      have h0 : Valued.v (algebraMap ℚ (w.1.adicCompletion ℚ) s₀) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hs₀.ne')
      rw [map_mul, map_mul, map_inv₀, map_inv₀, hw w, mul_inv_cancel₀ h0])
    (by
      have h0 : padicNorm p s₀ ≠ 0 := fun h => hs₀.ne' (padicNorm.zero_of_padicNorm_eq_zero h)
      rw [← div_eq_mul_inv, padicNorm.div, hp, div_self h0])
  exact (mul_inv_eq_one₀ hs₀.ne').1 h
end GlobalTheory.SimBound
