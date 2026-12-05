-- Prove2me | solution 1 for WeilConjectures.Etale.genSheaf_pullback_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:58.679989+00:00
-- url     : https://prove2.me/submissions/f3b9c804-53de-463a-8091-96870a5a80f9

import Mathlib
import Definitions.hex_e1.hex_93.Def_WeilConjectures_PoincareDuality_RelDualityLocal
import Theorems.hex_ec.hex_94.Thm_WeilConjectures_Etale_CohPb_pullbackFreeIso_comp_inv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genSheaf_pullback_paste`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.Etale.CohPb (bcComp)

open WeilConjectures WeilConjectures.Etale in

/-- Pullback identifications of generator sheaves compose -/
theorem _root_.solution {X X' X'' : Scheme.{0}} (w₁ : X'' ⟶ X') (w₂ : X' ⟶ X)
    (N : ℕ) (A : X.Etale)
    (e₂ : (smallEtalePullback w₂).obj (genSheaf A N) ⟶ genSheaf ((smallEtaleBaseChange w₂).obj A) N)
    (he₂ : (smallEtalePullback w₂).map (freeToGen N A) ≫ e₂ =
      (pullbackFreeIso w₂ A).hom ≫ freeToGen N ((smallEtaleBaseChange w₂).obj A))
    (e₁ : (smallEtalePullback w₁).obj (genSheaf ((smallEtaleBaseChange w₂).obj A) N) ⟶
      genSheaf ((smallEtaleBaseChange w₁).obj ((smallEtaleBaseChange w₂).obj A)) N)
    (he₁ : (smallEtalePullback w₁).map (freeToGen N ((smallEtaleBaseChange w₂).obj A)) ≫ e₁ =
      (pullbackFreeIso w₁ ((smallEtaleBaseChange w₂).obj A)).hom ≫
        freeToGen N ((smallEtaleBaseChange w₁).obj ((smallEtaleBaseChange w₂).obj A))) :
    (smallEtalePullback (w₁ ≫ w₂)).map (freeToGen N A) ≫
        ((smallEtalePullbackComp w₁ w₂).hom.app (genSheaf A N) ≫ (smallEtalePullback w₁).map e₂ ≫ e₁ ≫
          genHomOf N ((bcComp w₁ w₂).inv.app A)) =
      (pullbackFreeIso (w₁ ≫ w₂) A).hom ≫ freeToGen N ((smallEtaleBaseChange (w₁ ≫ w₂)).obj A) := by
  have hc : (pullbackFreeIso (w₁ ≫ w₂) A).hom =
      (smallEtalePullbackComp w₁ w₂).hom.app _ ≫ (smallEtalePullback w₁).map (pullbackFreeIso w₂ A).hom ≫
        (pullbackFreeIso w₁ _).hom ≫ (freeSheafFunctor _).map ((bcComp w₁ w₂).inv.app A) := by
    have L := CohPb.pullbackFreeIso_comp_inv w₁ w₂ A
    have hR : ((freeSheafFunctor _).map ((bcComp w₁ w₂).hom.app A) ≫ (pullbackFreeIso w₁ _).inv ≫
        (smallEtalePullback w₁).map (pullbackFreeIso w₂ A).inv) ≫
        ((smallEtalePullback w₁).map (pullbackFreeIso w₂ A).hom ≫ (pullbackFreeIso w₁ _).hom ≫
          (freeSheafFunctor _).map ((bcComp w₁ w₂).inv.app A)) = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc (smallEtalePullback w₁), Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc, ← Functor.map_comp,
        Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rw [← L] at hR
    rw [← cancel_epi (pullbackFreeIso (w₁ ≫ w₂) A).inv, Iso.inv_hom_id, ← hR, Category.assoc]
  have nat := (smallEtalePullbackComp w₁ w₂).hom.naturality (freeToGen N A)
  simp only [Functor.comp_map] at nat
  rw [reassoc_of% nat, ← Functor.map_comp_assoc, he₂, Functor.map_comp_assoc, reassoc_of% he₁,
    ← freeToGen_naturality, hc]
  exact congrArg (fun k => (smallEtalePullbackComp w₁ w₂).hom.app _ ≫
    (smallEtalePullback w₁).map (pullbackFreeIso w₂ A).hom ≫ k) (Category.assoc _ _ _)

end
