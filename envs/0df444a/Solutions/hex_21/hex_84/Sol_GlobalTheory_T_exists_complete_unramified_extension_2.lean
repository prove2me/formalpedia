-- Prove2me | solution 2 for GlobalTheory.T.exists_complete_unramified_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:43.282957+00:00
-- url     : https://prove2.me/submissions/c84b564b-492d-4fe0-af97-1b9ea2b0b11a

import Mathlib
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteUnramifiedExtension
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteUnramifiedExtensionStatement
import Theorems.hex_9c.hex_ed.Thm_GlobalTheory_CompletionEtale_exists_completion
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B C : Type) [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C] (ψ : B →+* C), IsNoetherianRing C → IsLocalHom ψ → ψ.Flat → (IsLocalRing.maximalIdeal B).map ψ = IsLocalRing.maximalIdeal C → ((IsLocalRing.residue C).comp ψ).Finite → ((IsLocalRing.residue C).comp ψ).FormallyUnramified → ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (ι : C →+* R'), IsNoetherianRing R' ∧ IsAdicComplete (IsLocalRing.maximalIdeal R') R' ∧ IsLocalHom ι ∧ Function.Injective ι ∧ GlobalTheory.Toroidal.IsEtaleCompletion (ι.comp ψ) ∧ ((IsLocalRing.residue R').comp (ι.comp ψ)).FormallyUnramified := by
  first | exact @GlobalTheory.CompletionEtale.exists_completion | exact GlobalTheory.CompletionEtale.exists_completion | (intros; apply GlobalTheory.CompletionEtale.exists_completion <;> assumption)
end _root_.GlobalTheory.T
