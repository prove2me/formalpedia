-- Prove2me | solution 1 for GlobalTheory.T.local_artin_unit_of_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:13:19.480517+00:00
-- url     : https://prove2.me/submissions/8a9a49f3-1558-46aa-b190-b0f182fe5a13

import Mathlib
import Definitions.hex_69.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinUnitOfUniformizer
import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_4d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinUnitOfUniformizerStatement
import Theorems.hex_a6.hex_fd.Thm_GlobalTheory_HeckeTate_isUnit_artin_mul_zpow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a → ∀ (σ : Weil h) (π u : 𝒪[w.adicCompletion E]),
    Irreducible π → (u : w.adicCompletion E) = (a σ : w.adicCompletion E) * (π : w.adicCompletion E) ^ deg σ →
    IsUnit u := by
  first | exact @GlobalTheory.HeckeTate.isUnit_artin_mul_zpow | exact GlobalTheory.HeckeTate.isUnit_artin_mul_zpow | (intros; apply GlobalTheory.HeckeTate.isUnit_artin_mul_zpow <;> assumption)
end _root_.GlobalTheory.T
