-- Prove2me | solution 1 for GlobalTheory.Pass.LocDual.lenMod_eq_height_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:34.337003+00:00
-- url     : https://prove2.me/submissions/afc5bc80-63b9-490f-8205-afb606d2801d

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinset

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
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S H : Submodule O M) : BlochKatoDuality.lenMod S H = Order.height (S.map H.mkQ) := by
  show Module.length O (↥(S ⊔ H) ⧸ H.comap (S ⊔ H).subtype) = _
  have hker : LinearMap.ker (H.mkQ ∘ₗ (S ⊔ H).subtype) = H.comap (S ⊔ H).subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range (H.mkQ ∘ₗ (S ⊔ H).subtype) = S.map H.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup, Submodule.mkQ_map_self,
      sup_bot_eq]
  rw [← Module.length_submodule]
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((H.mkQ ∘ₗ (S ⊔ H).subtype).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).length_eq
end GlobalTheory.Pass.LocDual
