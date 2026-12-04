-- Prove2me | solution 1 for GlobalTheory.RayMaximal.unramIn_of_isModulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:23:12.020632+00:00
-- url     : https://prove2.me/submissions/fdae6869-281a-4e5a-a93e-7eed68981d08

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Theorems.hex_bb.hex_0f.Thm_GlobalTheory_RayMaximal_eq_of_forall_char
import Theorems.hex_38.hex_fa.Thm_GlobalTheory_NT_heckeVal_eq_zero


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
theorem _root_.solution {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {𝔪 : Ideal (𝓞 K)} (h : ∀ χ : (L ≃ₐ[K] L) →* ℂˣ, IsModulus L χ 𝔪) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hp : ¬ 𝔭.asIdeal ∣ 𝔪) : UnramIn L 𝔭 := fun σ hσ => eq_of_forall_char fun χ => by
  by_contra hne
  exact (h χ).2.1 𝔭 hp (heckeVal_eq_zero L χ 𝔭 fun H => hne (by rw [H σ hσ, map_one]))
end GlobalTheory.RayMaximal
