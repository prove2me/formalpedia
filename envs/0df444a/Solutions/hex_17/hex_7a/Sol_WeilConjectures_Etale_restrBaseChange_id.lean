-- Prove2me | solution 1 for WeilConjectures.Etale.restrBaseChange_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:07.763692+00:00
-- url     : https://prove2.me/submissions/a4b397e0-12d8-4ee2-b9a6-3cdf1fb64326

import Mathlib
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj
import Theorems.hex_2d.hex_a1.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_left
import Theorems.hex_3d.hex_22.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_right
import Theorems.hex_4d.hex_c2.Thm_WeilConjectures_Etale_derivedPushExchange_hom_eq
import Theorems.hex_72.hex_a0.Thm_WeilConjectures_Homological_mateEquiv_symm_iso_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrBaseChange_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction base change of the trivial square is the identification $1_*\cong\mathrm{id}$ -/
theorem _root_.solution {Y Q : Scheme.{0}} (k : Y ⟶ Q) [Etale k] (w : k ≫ 𝟙 Q = 𝟙 Y ≫ k)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf Q)) :
    (restrBaseChange w).app M ≫ (pushIdPlus Y).hom.app ((pullPlus (restr k)).obj M) =
      (pullPlus (restr k)).map ((pushIdPlus Q).hom.app M) := by
  have hβ : ∀ N, (derivedPushExchange w).hom.app N =
      (pushIdPlus Q).hom.app ((derivedPush k).obj N) ≫
        (derivedPush k).map ((pushIdPlus Y).inv.app N) := by
    intro N
    have r := derivedPushCompositionNatIso_id_right k N
    have l := derivedPushCompositionNatIso_id_left k N
    have r' : (derivedPushCompositionNatIso k (𝟙 Q)).inv.app N =
        (pushIdPlus Q).hom.app ((derivedPush k).obj N) ≫
          (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.comp_id k).symm)).app N := by
      rw [← cancel_epi ((derivedPushCompositionNatIso k (𝟙 Q)).hom.app N), Iso.hom_inv_id_app,
        reassoc_of% r]
      simp
    have l' : (derivedPushCompositionNatIso (𝟙 Y) k).hom.app N =
        (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.id_comp k))).app N ≫
          (derivedPush k).map ((pushIdPlus Y).inv.app N) := by
      rw [← l, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
      simp
    rw [derivedPushExchange_hom_eq, NatTrans.comp_app, NatTrans.comp_app, r', l']
    simp
  exact mateEquiv_symm_iso_id (restrDerivedAdj k) (pushIdPlus Q) (pushIdPlus Y)
    (derivedPushExchange w).hom hβ M

end WeilConjectures.Etale
end

end
