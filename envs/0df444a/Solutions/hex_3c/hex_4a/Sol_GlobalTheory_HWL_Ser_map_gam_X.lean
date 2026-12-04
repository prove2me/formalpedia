-- Prove2me | solution 1 for GlobalTheory.HWL.Ser.map_gam_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:49:07.259521+00:00
-- url     : https://prove2.me/submissions/7e2fceef-cf15-42de-b19c-93bbbe010fe1

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Theorems.hex_2d.hex_68.Thm_GlobalTheory_HWL_Ser_map_binomial_of_exp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Ser
open PowerSeries
variable {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
  [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L]
namespace GlobalTheory.HWL.Ser
theorem _root_.solution (f : O⟦X⟧ →ₐ[O] L⟦X⟧) (ζ : L) (hf : f X = C ζ * exp L - 1) (j a : ℕ)
    (hζ : ζ ^ l ^ j = 1) (c : ℤ_[l]) (hc : (l : ℤ_[l]) ^ j ∣ c - a) :
    f (GlobalTheory.Fon.gam O c X) = C (ζ ^ a) * rescale (algebraMap ℤ_[l] L c) (exp L) - 1 := by
  obtain ⟨w, hw⟩ := hc
  have hnat : ∀ k : ℕ, f (binomialSeries O (k : ℤ_[l])) = C (ζ ^ k) * rescale (k : L) (exp L) := by
    intro k
    rw [binomialSeries_nat, map_pow, map_add, map_one, hf, add_sub_cancel, mul_pow, exp_pow_eq_rescale_exp,
      map_pow]
  have h1 := map_binomial_of_exp (f.comp (GlobalTheory.Fon.gam O ((l ^ j : ℕ) : ℤ_[l]))) ((l ^ j : ℕ) : L) (by
    rw [AlgHom.comp_apply, GlobalTheory.Fon.gam_X, map_sub, hnat, hζ, map_one, map_one, one_mul]) w
  rw [AlgHom.comp_apply, GlobalTheory.Fon.gam_binomialSeries] at h1
  have h2 : c = (a : ℤ_[l]) + ((l ^ j : ℕ) : ℤ_[l]) * w := by
    push_cast; linear_combination hw
  rw [GlobalTheory.Fon.gam_X, map_sub, map_one, h2, binomialSeries_add, map_mul, h1, hnat, mul_assoc,
    exp_mul_exp_eq_exp_add, map_add, map_mul, map_natCast, map_natCast]
end GlobalTheory.HWL.Ser
