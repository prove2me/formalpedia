-- Prove2me | solution 1 for GlobalTheory.Pass.LocDual.lenMod_span_le_of_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:52.286919+00:00
-- url     : https://prove2.me/submissions/d37a6015-c718-47e5-9f36-6bfa2f348e1e

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinset
import Theorems.hex_13.hex_a4.Thm_GlobalTheory_Pass_LocDual_lenMod_eq_height_map
import Theorems.hex_95.hex_2e.Thm_GlobalTheory_Pass_LocDual_height_map_span_le_of_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual
namespace GlobalTheory.Pass.LocDual
theorem _root_.solution : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S : Set M) (H : Submodule O M) (b : ℕ∞),
    (∀ F : Finset M, (↑F : Set M) ⊆ S → BlochKatoDuality.lenMod (Submodule.span O (↑F : Set M)) H ≤ b) →
    BlochKatoDuality.lenMod (Submodule.span O S) H ≤ b := by
  intro O M _ _ _ S H b h
  rw [lenMod_eq_height_map]
  apply height_map_span_le_of_finset H.mkQ S b
  intro F hF
  rw [← lenMod_eq_height_map]
  exact h F hF
end GlobalTheory.Pass.LocDual
