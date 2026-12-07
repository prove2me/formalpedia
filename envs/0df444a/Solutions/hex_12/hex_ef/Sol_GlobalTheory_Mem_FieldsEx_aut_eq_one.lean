-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.aut_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:20.233395+00:00
-- url     : https://prove2.me/submissions/04d9bd8d-b581-4a1d-8e97-809244567900

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFiniteStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFiniteStatement
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipalStatement
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofiniteStatement
import Definitions.hex_f5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobeniusStatement
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTopStatement
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClassStatement
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterValueViaPowerGeneratorStatement
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharacterValueMemKummerFieldStatement
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Theorems.hex_40.hex_3b.Thm_GlobalTheory_T_exists_two_primes_same_norm_of_trivial_frobenius
import Theorems.hex_fd.hex_15.Thm_GlobalTheory_T_not_injective_two_primes_equal_norm_cofinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution (S : Set (HeightOneSpectrum (𝓞 E))) (hS : S.Finite) (F : Type) [Field F] [NumberField F]
    [Algebra E F] (h : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → IsFrob F v 1) (σ : F ≃ₐ[E] F) : σ = 1 := by
  by_contra hσ
  obtain ⟨T, hT, H⟩ := GlobalTheory.T.exists_two_primes_same_norm_of_trivial_frobenius E F σ hσ
  choose P Q hne hP hQ nP nQ using fun v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S ∪ T} =>
    H v.1 (fun hv => v.2 (Or.inr hv)) (h v.1 fun hv => v.2 (Or.inl hv))
  let f : {v : HeightOneSpectrum (𝓞 E) // v ∉ S ∪ T} × Bool → HeightOneSpectrum (𝓞 F) :=
    fun x => bif x.2 then P x.1 else Q x.1
  have ho : ∀ x, (f x).asIdeal.under (𝓞 E) = x.1.1.asIdeal := by
    rintro ⟨v, _ | _⟩
    exacts [(hQ v).over.symm, (hP v).over.symm]
  refine GlobalTheory.T.not_injective_two_primes_equal_norm_cofinite E F _ (hS.union hT) f ?_ ?_
  · rintro ⟨v, b⟩ ⟨w, c⟩ e
    obtain rfl : v = w := Subtype.ext (HeightOneSpectrum.ext ((ho (v, b)).symm.trans (by rw [e]; exact ho (w, c))))
    rcases b with _ | _ <;> rcases c with _ | _
    exacts [rfl, absurd e.symm (hne v), absurd e (hne v), rfl]
  · rintro ⟨v, _ | _⟩
    exacts [nQ v, nP v]
end GlobalTheory.Mem.FieldsEx
