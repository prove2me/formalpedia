-- Prove2me | Definitions.hex_19.hex_ab.Def_WeilConjectures_Etale_ShriekFiniteEtaleAux
-- name    : WeilConjectures_Etale_ShriekFiniteEtaleAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:00.532511+00:00
-- url     : https://prove2.me/theorems/19abd79b-6b36-5f6f-932d-8ab208f67279
-- title:
--   Graphs and diagonal pieces for a finite étale morphism
-- statement:
--   For $\pi:Y\to X$ finite étale (universe $0$) and an étale $Y$-object $V$:
--   - `WV π V` $=V\times_XY$, `graph π V`: $V\to V\times_XY$; `Uo π V` the base change of $V$ along the first projection of $Y\times_XY$; `eV`, `graphP`, `gV`, `gV'`, `nV`: comparison maps through the diagonal.
--   - `CV π V`, `cV π V`: the part of $V\times_XY$ off the diagonal and its inclusion.
--   - `gamS π`: $\mathrm{id}\to$ restriction along the second projection then along the diagonal; `Anu π`: $\mathrm{id}\to$ pushforward along the diagonal then the first projection.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Graphs and diagonal pieces for a finite étale morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

lemma map_map_apply {S : Scheme.{0}} (F : SmallEtaleAbelianSheaf S) {A B C : S.Etale}
    (f : A ⟶ B) (g : B ⟶ C) (y : ToType (F.obj.obj (op C))) :
    F.obj.map f.op (F.obj.map g.op y) = F.obj.map (f ≫ g).op y := by
  rw [op_comp, Functor.map_comp]; rfl

lemma eq_zero_of_isZero {S : Scheme.{0}} {G : SmallEtaleAbelianSheaf S} (h : IsZero G)
    (V : (S.Etale)ᵒᵖ) (z : ToType (G.obj.obj V)) : z = 0 := by
  have h2 : IsZero (G.obj.obj V) :=
    ((evaluation _ _).obj V).map_isZero ((sheafToPresheaf _ _).map_isZero h)
  exact (AddCommGrpCat.isZero_iff_subsingleton.1 h2).elim z 0

lemma bcMap_left {S T : Scheme.{0}} (f : S ⟶ T) {A B : T.Etale} (g : A ⟶ B) :
    ((smallEtaleBaseChange f).map g).left =
      pullback.lift (pullback.fst A.hom f ≫ g.left) (pullback.snd A.hom f)
        (by rw [Category.assoc, MorphismProperty.Over.w g, pullback.condition]) := rfl

lemma etaleUnit_left {U S : Scheme.{0}} (j : U ⟶ S) [Etale j] (V : U.Etale) :
    ((etaleMapAdj j).unit.app V).left =
      (pullback.lift (𝟙 V.left) V.hom (by simp) : V.left ⟶ pullback (V.hom ≫ j) j) := rfl

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- The étale object `V ×_X Y` over `Y`. -/
abbrev WV (V : Y.Etale) : Y.Etale := (smallEtaleBaseChange π).obj ((etaleMap π).obj V)

/-- The graph morphism `V ⟶ V ×_X Y`. -/
def graph (V : Y.Etale) : V ⟶ WV π V := (etaleMapAdj π).unit.app V

/-- The base change of `V` along the first projection of `Y ×_X Y`. -/
abbrev Uo (V : Y.Etale) : (pullback π π).Etale :=
  (smallEtaleBaseChange (pullback.fst π π)).obj V

/-- Comparison of `V ×_X Y` with the object over `Y ×_X Y`. -/
def eV (V : Y.Etale) : WV π V ⟶ (etaleMap (pullback.snd π π)).obj (Uo π V) :=
  (shriekSiteIso π π).hom.app V

/-- The graph map into `Uo π V` through the diagonal. -/
def graphP (V : Y.Etale) : (etaleMap (pullback.diagonal π)).obj V ⟶ Uo π V :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 V.left) (V.hom ≫ pullback.diagonal π)
    (by simp)) (pullback.lift_snd _ _ _)

/-- Identification of the iterated étale image along the diagonal with `V`. -/
def gV (V : Y.Etale) :
    (etaleMap (pullback.snd π π)).obj ((etaleMap (pullback.diagonal π)).obj V) ⟶ V :=
  MorphismProperty.Over.homMk (𝟙 _) (by simp)

/-- The inverse identification of `V` with the iterated étale image along the diagonal. -/
def gV' (V : Y.Etale) :
    V ⟶ (etaleMap (pullback.snd π π)).obj ((etaleMap (pullback.diagonal π)).obj V) :=
  MorphismProperty.Over.homMk (𝟙 _) (by simp)

lemma gV'_gV (V : Y.Etale) : gV' π V ≫ gV π V = 𝟙 V := by
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

omit [IsFinite π] in
lemma graph_eV_aux {A : Scheme.{0}} (a : A ⟶ Y) :
    (pullback.lift (𝟙 A) a (by simp) : A ⟶ pullback (a ≫ π) π) ≫
      (pullbackRightPullbackFstIso π π a).inv =
    pullback.lift (𝟙 A) (a ≫ pullback.diagonal π) (by simp) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackRightPullbackFstIso_inv_fst, pullback.lift_fst, pullback.lift_fst]
  · apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [pullbackRightPullbackFstIso_inv_snd_fst, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      exact Category.id_comp a
    · simp only [Category.assoc]
      rw [pullbackRightPullbackFstIso_inv_snd_snd, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc, pullback.diagonal_snd, Category.comp_id]

lemma graph_comp_eV (V : Y.Etale) :
    graph π V ≫ eV π V = gV' π V ≫ (etaleMap (pullback.snd π π)).map (graphP π V) := by
  apply MorphismProperty.Over.Hom.ext
  exact (graph_eV_aux π V.hom).trans (Category.id_comp _).symm

lemma nV_aux (V : Y.Etale) :
    (pullback.fst (pullback.snd V.hom (pullback.fst π π)) (pullback.diagonal π) ≫
      pullback.fst V.hom (pullback.fst π π)) ≫ V.hom =
      pullback.snd (pullback.snd V.hom (pullback.fst π π)) (pullback.diagonal π) := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
    Category.assoc, pullback.diagonal_fst, Category.comp_id]

/-- The projection from the diagonal base change of `Uo π V` to `V`. -/
def nV (V : Y.Etale) : (smallEtaleBaseChange (pullback.diagonal π)).obj (Uo π V) ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst _ _ ≫ pullback.fst _ _) (nV_aux π V)

omit [IsFinite π] in
lemma unit_graphP_nV_aux {A : Scheme.{0}} (a : A ⟶ Y) :
    (pullback.lift (𝟙 A) a (by simp) :
        A ⟶ pullback (a ≫ pullback.diagonal π) (pullback.diagonal π)) ≫
      pullback.lift (pullback.fst (a ≫ pullback.diagonal π) (pullback.diagonal π) ≫
          (pullback.lift (𝟙 A) (a ≫ pullback.diagonal π) (by simp) :
            A ⟶ pullback a (pullback.fst π π)))
        (pullback.snd (a ≫ pullback.diagonal π) (pullback.diagonal π))
        (by rw [Category.assoc, pullback.lift_snd, pullback.condition]) ≫
      pullback.fst (pullback.snd a (pullback.fst π π)) (pullback.diagonal π) ≫
        pullback.fst a (pullback.fst π π) = 𝟙 A := by
  rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
    pullback.lift_fst]

lemma unit_graphP_nV (V : Y.Etale) :
    (etaleMapAdj (pullback.diagonal π)).unit.app V ≫
      (smallEtaleBaseChange (pullback.diagonal π)).map (graphP π V) ≫ nV π V = 𝟙 V := by
  apply MorphismProperty.Over.Hom.ext
  exact unit_graphP_nV_aux π V.hom

/-- The part of `Uo π V` off the diagonal. -/
abbrev CV (V : Y.Etale) : (openCompl (pullback.diagonal π)).toScheme.Etale :=
  (smallEtaleBaseChange (jCompl (pullback.diagonal π))).obj (Uo π V)

/-- The inclusion of the off-diagonal part into `V ×_X Y`. -/
def cV (V : Y.Etale) :
    (etaleMap (pullback.snd π π)).obj ((etaleMap (jCompl (pullback.diagonal π))).obj (CV π V)) ⟶
      WV π V :=
  (etaleMap (pullback.snd π π)).map ((etaleMapAdj (jCompl (pullback.diagonal π))).counit.app
    (Uo π V)) ≫ (shriekSiteIso π π).inv.app V

lemma cV_comp_eV (V : Y.Etale) :
    cV π V ≫ eV π V = (etaleMap (pullback.snd π π)).map
      ((etaleMapAdj (jCompl (pullback.diagonal π))).counit.app (Uo π V)) := by
  simp [cV, eV]

lemma eq_graph_of {A : Scheme.{0}} (a : A ⟶ Y) {Ω : Type} [Field Ω]
    (z : Spec (.of Ω) ⟶ pullback (a ≫ π) π)
    (h : z ≫ pullback.snd (a ≫ π) π = z ≫ pullback.fst (a ≫ π) π ≫ a) :
    z = (z ≫ pullback.fst (a ≫ π) π) ≫ (pullback.lift (𝟙 A) a (by simp) :
      A ⟶ pullback (a ≫ π) π) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, h, Category.assoc]

/-- The natural map from the identity to restriction along the second projection and the diagonal. -/
def gamS : 𝟭 (SmallEtaleAbelianSheaf Y) ⟶
    restr (pullback.snd π π) ⋙ restr (pullback.diagonal π) where
  app F :=
    { hom :=
        { app := fun V ↦ F.obj.map (gV π V.unop).op
          naturality := fun V V' g ↦ by
            change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
            rw [← F.obj.map_comp, ← F.obj.map_comp]
            congr 1 } }
  naturality F G φ := by
    ext V a
    exact (NatTrans.naturality_apply φ.hom (gV π V.unop).op a).symm

omit [IsFinite π] in
lemma nat_aux {A B : Scheme.{0}} (a : A ⟶ Y) (b : B ⟶ Y) (f : A ⟶ B) (hf : f ≫ b = a) :
    (pullback.fst (pullback.snd a (pullback.fst π π)) (pullback.diagonal π) ≫
        pullback.fst a (pullback.fst π π)) ≫ f =
      pullback.lift (pullback.fst (pullback.snd a (pullback.fst π π)) (pullback.diagonal π) ≫
          pullback.lift (pullback.fst a (pullback.fst π π) ≫ f) (pullback.snd a (pullback.fst π π))
            (by rw [Category.assoc, hf, pullback.condition]))
        (pullback.snd (pullback.snd a (pullback.fst π π)) (pullback.diagonal π))
        (by rw [Category.assoc, pullback.lift_snd, pullback.condition]) ≫
      pullback.fst (pullback.snd b (pullback.fst π π)) (pullback.diagonal π) ≫
        pullback.fst b (pullback.fst π π) := by
  rw [pullback.lift_fst_assoc]
  simp only [Category.assoc]
  rw [pullback.lift_fst]

/-- The natural map from the identity to pushforward along the diagonal and the first projection. -/
def Anu : 𝟭 (SmallEtaleAbelianSheaf Y) ⟶
    smallEtalePushforward (pullback.diagonal π) ⋙ smallEtalePushforward (pullback.fst π π) where
  app F :=
    { hom :=
        { app := fun V ↦ F.obj.map (nV π V.unop).op
          naturality := fun V V' g ↦ by
            change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
            rw [← F.obj.map_comp, ← F.obj.map_comp]
            congr 1
            apply Quiver.Hom.unop_inj
            apply MorphismProperty.Over.Hom.ext
            exact nat_aux π _ _ g.unop.left (MorphismProperty.Over.w g.unop) } }
  naturality F G φ := by
    ext V a
    exact (NatTrans.naturality_apply φ.hom (nV π V.unop).op a).symm

lemma restrAdj_counit_apply {U S : Scheme.{0}} (j : U ⟶ S) [Etale j]
    (F : SmallEtaleAbelianSheaf U) (V : U.Etale) (y) :
    ((restrAdj j).counit.app F).hom.app (op V) y = F.obj.map ((etaleMapAdj j).unit.app V).op y :=
  rfl

end WeilConjectures.Etale.ShriekFin


