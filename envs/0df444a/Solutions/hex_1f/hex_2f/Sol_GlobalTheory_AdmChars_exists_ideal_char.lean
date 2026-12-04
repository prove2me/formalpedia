-- Prove2me | solution 1 for GlobalTheory.AdmChars.exists_ideal_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:00:07.494462+00:00
-- url     : https://prove2.me/submissions/1a9da711-c35f-4e56-bebd-504044fcebb8

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_f1.hex_84.Thm_GlobalTheory_AdmChars_GenAway_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.AdmChars
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ J, ∃ α, GenAway S J α) {B : Type} [CommGroup B]
    (ω : Eˣ →* B) (hω : sUnits E S ≤ ω.ker) :
    ∃ f : (FractionalIdeal (𝓞 E)⁰ E)ˣ →* B, ∀ J α, GenAway S J α → f J = ω α := by
  choose g hg using hS
  have key : ∀ J α β, GenAway S J α → GenAway S J β → ω α = ω β := fun J α β h h' => by
    rw [← div_eq_one, ← map_div]
    refine hω fun v hv => ?_
    rw [Units.val_div_eq_div_val, map_div₀, h v hv, h' v hv, div_self exp_ne_zero]
  exact ⟨MonoidHom.mk' (fun J => ω (g J)) fun J K => by
    rw [← map_mul]; exact key _ _ _ (hg _) ((hg J).mul (hg K)), fun J α h => key J _ _ (hg J) h⟩
end GlobalTheory.AdmChars
