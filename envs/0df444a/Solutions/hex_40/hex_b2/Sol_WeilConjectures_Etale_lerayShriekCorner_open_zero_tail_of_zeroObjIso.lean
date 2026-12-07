-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_of_zeroObjIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T12:04:09.405492+00:00
-- url     : https://prove2.me/submissions/c6bc0cbb-4ff9-4825-8987-1cb6882fea7b

import Mathlib
import Theorems.hex_d3.hex_ec.Thm_WeilConjectures_Etale_lerayShriekCorner_open_zero_tail_sheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_of_zeroObjIso`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.r2cShriekLimits

private theorem r2c_cc {C : Type*} [Category C] {A B Z : C} {f f' : A ⟶ B} {g g' : B ⟶ Z} (h1 : f = f')
    (h2 : g = g') : f ≫ g = f' ≫ g' := by rw [h1, h2]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekCorner_open_zero_tail_aux {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) (n : ℕ) :
    (shriekHigherNatIso (ι ≫ k) q n).inv.app (G.obj x) ≫
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
              ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q (n : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                    (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (higherDirectImage q n).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) := by
  rw [← cancel_epi ((shriekHigherNatIso (ι ≫ k) q n).hom.app (G.obj x)), Iso.hom_inv_id_app_assoc]
  have T := lerayShriekCorner_open_zero_tail_sheaf ι k q (G.obj x) n
  rw [show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, Category.comp_id] at T
  simp only [Functor.map_comp, Category.assoc] at T ⊢
  refine Eq.trans ?_ (T.trans ?_)
  · refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    rfl
  · refine r2c_cc ?_ ?_
    · rfl
    refine r2c_cc ?_ ?_
    · rfl
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekCorner_open_zero_tail_of_objIso_old {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) (n : ℕ) :
    (shriekHigherNatIso (ι ≫ k) q n).inv.app (G.obj x) ≫
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
              ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q (n : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                    (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (rfShriekObjIso (ι ≫ k) q n (G.obj x)).hom ≫ ((higherDirectImage q n).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x)))) ≫
      (RfShriek.higher k q n).map (rfShriekZeroObjIso ι (G.obj x)).inv := by
  have h := lerayShriekCorner_open_zero_tail_aux ι k q G x n
  rw [show (rfShriekObjIso (ι ≫ k) q n (G.obj x)).hom = 𝟙 _ from rfl,
    show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Final step of the computation of the Leray corner with an open first step, ends read by identity isomorphisms -/
theorem _root_.solution {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) (n : ℕ) :
    (shriekHigherNatIso (ι ≫ k) q n).inv.app (G.obj x) ≫
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
              ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q (n : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map (rfShriekZeroObjIso ι (G.obj x)).inv ≫
                    (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (rfShriekObjIso (ι ≫ k) q n (G.obj x)).hom ≫ ((higherDirectImage q n).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x)))) ≫
      (RfShriek.higher k q n).map (rfShriekZeroObjIso ι (G.obj x)).inv := by
  have H := lerayShriekCorner_open_zero_tail_of_objIso_old ι k q G x n
  nth_rw 1 [show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact H

end WeilConjectures.Etale
end

end
