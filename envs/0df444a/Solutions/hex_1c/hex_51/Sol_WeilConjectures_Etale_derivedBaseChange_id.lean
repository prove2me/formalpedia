-- Prove2me | solution 1 for WeilConjectures.Etale.derivedBaseChange_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:26.029179+00:00
-- url     : https://prove2.me/submissions/ed3bc82d-87fc-401b-a875-bb0226fc0da3

import Mathlib
import Theorems.hex_2d.hex_a1.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_left
import Theorems.hex_3d.hex_22.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_right
import Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
import Theorems.hex_72.hex_a0.Thm_WeilConjectures_Homological_mateEquiv_symm_iso_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedBaseChange_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X X' : Scheme.{0}}

/-- The derived base change map of the identity square is normalized -/
theorem _root_.solution (vX : X' ⟶ X) (w : vX ≫ 𝟙 X = 𝟙 X' ≫ vX)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedBaseChange w).app M ≫ (pushIdPlus X').hom.app ((derivedPull vX).obj M) =
      (derivedPull vX).map ((pushIdPlus X).hom.app M) := by
  have hβ : ∀ N, (derivedPushExchange w).hom.app N =
      (pushIdPlus X).hom.app ((derivedPush vX).obj N) ≫
        (derivedPush vX).map ((pushIdPlus X').inv.app N) := by
    intro N
    have r := derivedPushCompositionNatIso_id_right vX N
    have l := derivedPushCompositionNatIso_id_left vX N
    have r' : (derivedPushCompositionNatIso vX (𝟙 X)).inv.app N =
        (pushIdPlus X).hom.app ((derivedPush vX).obj N) ≫
          (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.comp_id vX).symm)).app N := by
      rw [← cancel_epi ((derivedPushCompositionNatIso vX (𝟙 X)).hom.app N), Iso.hom_inv_id_app,
        reassoc_of% r]
      simp
    have l' : (derivedPushCompositionNatIso (𝟙 X') vX).hom.app N =
        (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.id_comp vX))).app N ≫
          (derivedPush vX).map ((pushIdPlus X').inv.app N) := by
      rw [← l, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
      simp
    rw [derivedPushExchange_hom_eq, NatTrans.comp_app, NatTrans.comp_app, r', l']
    simp
  exact mateEquiv_symm_iso_id (derivedPullPushAdjunction vX) (pushIdPlus X) (pushIdPlus X')
    (derivedPushExchange w).hom hβ M

end WeilConjectures.Etale
end

end
