-- Prove2me | solution 1 for GlobalTheory.ReflVal.reflect_of_finEps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:50:38.548576+00:00
-- url     : https://prove2.me/submissions/935f15ad-177c-467d-b321-8621830ea16e

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_bb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameCharStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEpsilonFactorTameFiniteOrderTwistStatement
import Definitions.hex_72.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNuValuesTwistOnlyRamifiedEqOneStatement
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAndNuRamifiedPlaceDegreeOneExponentTwoStatement
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistOnlyRamifiedPlacePrimeResidueDvdNormStatement
import Definitions.hex_d3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReflectionOfFunctionalEquation
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_e3.hex_89.Thm_GlobalTheory_T_isPrimitiveHeckeLFunction_inv_of_trivialOnMaxReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open GlobalTheory GlobalTheory.ReflVal
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ReflVal
theorem _root_.solution (hFE : GlobalTheory.Published.HeckeTateFunctionalEquation) [IsCMField E] {I : Type} [Fintype I]
    {φ : I → E →+* ℂ} (hφ : IsCMType φ) {m : I → ℤ} (hm0 : ∃ i, m i ≠ 0) {χ χ₀ : HChar E} (hu : IsUnitary χ)
    (hu₀ : IsUnitary χ₀) (hi : HasInf χ φ m) (hi₀ : HasInf χ₀ φ m) (ht : TrivOnF χ) (ht₀ : TrivOnF χ₀)
    {a a₀ : HeightOneSpectrum (𝓞 E) →₀ ℕ} (ha : ∀ w, ExpAt χ w (a w)) (ha₀ : ∀ w, ExpAt χ₀ w (a₀ w)) {Λ Λ₀ : ℂ → ℂ}
    (hΛ : IsHeckeL χ Λ) (hΛ₀ : IsHeckeL χ₀ Λ₀) {s e : ℂ} (hs : ∀ (i : I) (k : ℕ), s + ((|m i| : ℤ) : ℂ) ≠ -k)
    (hs' : ∀ (i : I) (k : ℕ), 1 - s + ((|m i| : ℤ) : ℂ) ≠ -k) (he : finEps χ a s = e * finEps χ₀ a₀ s) :
    Λ s * Λ₀ (1 - s) = e * (Λ (1 - s) * Λ₀ s) := by
  have hcm := hFE.cm
  have h1 := hcm E I φ m χ a Λ Λ hφ hu hi hm0 ha hΛ (GlobalTheory.T.isPrimitiveHeckeLFunction_inv_of_trivialOnMaxReal E χ Λ ht hΛ) s hs hs'
  have h0 := hcm E I φ m χ₀ a₀ Λ₀ Λ₀ hφ hu₀ hi₀ hm0 ha₀ hΛ₀ (GlobalTheory.T.isPrimitiveHeckeLFunction_inv_of_trivialOnMaxReal E χ₀ Λ₀ ht₀ hΛ₀) s hs hs'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have hL : LInf m s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero (hs i))
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [he] at h1
  refine mul_left_cancel₀ hL ?_
  linear_combination Λ₀ (1 - s) * h1 - e * Λ (1 - s) * h0
end GlobalTheory.ReflVal
