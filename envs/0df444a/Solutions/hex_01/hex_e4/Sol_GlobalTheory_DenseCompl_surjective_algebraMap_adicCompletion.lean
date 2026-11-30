-- Prove2me | solution 1 for GlobalTheory.DenseCompl.surjective_algebraMap_adicCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:52:08.391903+00:00
-- url     : https://prove2.me/submissions/3d2bbe7b-15c1-4c64-b62a-ba5bc53b4ea7

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_dc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SurjectiveAlgebraMapAdicCompletionCompleteDvr
import Theorems.hex_65.hex_2b.Thm_GlobalTheory_DenseCompl_exists_eq_algebraMap_of_valued_le_one
import Theorems.hex_8f.hex_f9.Thm_GlobalTheory_DenseCompl_valuation_uniformiser
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open GlobalTheory GlobalTheory.DenseCompl
namespace GlobalTheory.DenseCompl
theorem _root_.solution : ∀ {W Qq : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (π : W)
    (hπ : Irreducible π) (hc : IsAdicComplete (Ideal.span {π}) W) (v : HeightOneSpectrum W),
    Function.Surjective (algebraMap Qq (v.adicCompletion Qq)) := by
  intro W Qq _ _ _ _ _ _ π hπ hc v a
  by_cases ha : Valued.v a ≤ 1
  · obtain ⟨L, hL⟩ := exists_eq_algebraMap_of_valued_le_one hπ hc v ha
    exact ⟨_, hL.symm⟩
  have ha0 : Valued.v a ≠ 0 := fun h => ha (h ▸ zero_le')
  set p := algebraMap Qq (v.adicCompletion Qq) (algebraMap W Qq π) with hpdef
  have hp : Valued.v p = exp (-1) := by
    rw [hpdef, GlobalTheory.Idele.valued_algebraMap, valuation_uniformiser hπ v]
  have hp0 : p ≠ 0 := fun h => exp_ne_zero (by rw [← hp, h, map_zero] : exp (-1 : ℤ) = 0)
  set m := (log (Valued.v a)).toNat
  have hva : Valued.v a = exp (log (Valued.v a)) := (exp_log ha0).symm
  have hle : Valued.v (a * p ^ m) ≤ 1 := by
    rw [map_mul, map_pow, hva, hp, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
    have := Int.self_le_toNat (log (Valued.v a))
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  obtain ⟨L, hL⟩ := exists_eq_algebraMap_of_valued_le_one hπ hc v hle
  refine ⟨algebraMap W Qq L / algebraMap W Qq π ^ m, ?_⟩
  rw [map_div₀, map_pow, ← hL, ← hpdef, mul_div_cancel_right₀ _ (pow_ne_zero _ hp0)]
end GlobalTheory.DenseCompl
