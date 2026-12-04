-- Prove2me | solution 1 for GlobalTheory.RayMaximal.closure_isFrob_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:25.52008+00:00
-- url     : https://prove2.me/submissions/dff90f0b-17b0-42b7-be6c-7f2e4531d2a0

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_41.hex_2c.Thm_GlobalTheory_Mem_FieldsEx_closure_frob_eq_top
import Theorems.hex_40.hex_df.Thm_GlobalTheory_Mem_Fld_exists_two_primes_of_isFrob_one
import Theorems.hex_76.hex_04.Thm_GlobalTheory_Mem_ZetaPole_not_injective_double_primes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayMaximal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayMaximal
theorem _root_.solution (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] {𝔪 : Ideal (𝓞 K)}
    (hm : 𝔪 ≠ ⊥) :
    Subgroup.closure {σ : M ≃ₐ[K] M | ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔪 ∧ IsFrob M 𝔭 σ} = ⊤ := by
  have hS : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ 𝔪}.Finite := Ideal.finite_factors hm
  refine GlobalTheory.Mem.FieldsEx.closure_frob_eq_top K M _ hS fun F _ _ _ hF σ => ?_
  by_contra hσ
  obtain ⟨T, hT, H⟩ := GlobalTheory.Mem.Fld.exists_two_primes_of_isFrob_one K F σ hσ
  choose P Q hne hP hQ hNP hNQ using fun v : {v // v ∉ {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ 𝔪} ∪ T} =>
    H v.1 (fun h => v.2 (Or.inr h)) (hF v.1 fun h => v.2 (Or.inl h))
  have hu : ∀ x : _ × Bool, (cond x.2 (P x.1) (Q x.1)).asIdeal.under (𝓞 K) = x.1.1.asIdeal := by
    rintro ⟨v, _ | _⟩
    exacts [(hQ v).over.symm, (hP v).over.symm]
  refine GlobalTheory.Mem.ZetaPole.not_injective_double_primes K F _ (hS.union hT) (fun x => cond x.2 (P x.1) (Q x.1))
    (fun x y h => ?_) ?_
  · have e : x.1 = y.1 := Subtype.ext (HeightOneSpectrum.ext (by rw [← hu x, ← hu y]; exact congrArg _ (congrArg _ h)))
    obtain ⟨v, a⟩ := x
    obtain ⟨w, b⟩ := y
    obtain rfl : v = w := e
    cases a <;> cases b
    exacts [rfl, absurd h.symm (hne v), absurd h (hne v), rfl]
  · rintro ⟨v, _ | _⟩
    exacts [hNQ v, hNP v]
end GlobalTheory.RayMaximal
