-- Prove2me | Definitions.hex_be.hex_66.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExtendPushNat
-- name    : WeilConjectures_PoincareDuality_TraceFKDerivedExtendPushNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:02.770389+00:00
-- url     : https://prove2.me/theorems/be665b38-3551-5293-9ee9-ad5e029827d9
-- title:
--   Extension of complexes from N to Z commutes with functors
-- statement:
--   `extendPushNatIso`: extending a complex indexed by $\mathbb N$ to $\mathbb Z$ commutes with applying an additive functor.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension of complexes from N to Z commutes with functors -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open WeilConjectures.TraceFormula.Proj

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

private lemma extendPush_square {a a' b b' : A} (x : a ≅ a') (y : b ≅ b') (m : a' ⟶ b')
    {c d : B} (w : c ≅ F.obj a') (z : d ≅ F.obj b') :
    (F.map x.hom ≫ F.map m ≫ F.map y.inv) ≫ F.map y.hom ≫ 𝟙 _ ≫ z.inv =
      (F.map x.hom ≫ 𝟙 _ ≫ w.inv) ≫ w.hom ≫ F.map m ≫ z.inv := by
  simp only [Category.assoc, Category.id_comp, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency.types false in
private lemma extendPush_naturality
    {K L : CochainComplex A ℕ} (m : K ⟶ L) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex.extendMap m ComplexShape.embeddingUpNat) ≫
      extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj L)) =
    extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj K)) ≫
      HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map m)
        ComplexShape.embeddingUpNat := by
  let e := ComplexShape.embeddingUpNat
  ext i
  by_cases h : ∃ k, e.f k = i
  · obtain ⟨k, hk⟩ := h
    change ComplexShape.embeddingUpNat.f k = i at hk
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    erw [HomologicalComplex.extendMap_f m ComplexShape.embeddingUpNat hk,
      HomologicalComplex.extendMap_f ((F.mapHomologicalComplex (.up ℕ)).map m)
        ComplexShape.embeddingUpNat hk,
      extendMapG_f F ComplexShape.embeddingUpNat _ hk,
      extendMapG_f F ComplexShape.embeddingUpNat _ hk]
    simp only [Functor.map_comp, Functor.mapHomologicalComplex_map_f, HomologicalComplex.id_f]
    exact extendPush_square F (K.extendXIso ComplexShape.embeddingUpNat hk)
      (L.extendXIso ComplexShape.embeddingUpNat hk) (m.f k)
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso ComplexShape.embeddingUpNat hk)
      (((F.mapHomologicalComplex (.up ℕ)).obj L).extendXIso ComplexShape.embeddingUpNat hk)
  · exact (F.map_isZero (K.isZero_extend_X e i (fun j hj ↦ h ⟨j, hj⟩))).eq_of_src _ _

/-- Extension from `ℕ` to `ℤ` commutes with applying an additive functor. -/
def extendPushNatIso :
    ComplexShape.embeddingUpNat.extendFunctor A ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℕ) ⋙ ComplexShape.embeddingUpNat.extendFunctor B :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _
      (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex (.up ℕ)).obj K)))
      (isIso_extendMapG_id F ComplexShape.embeddingUpNat K))
    (fun m ↦ extendPush_naturality F m)

end WeilConjectures.PoincareDuality.TraceFK


