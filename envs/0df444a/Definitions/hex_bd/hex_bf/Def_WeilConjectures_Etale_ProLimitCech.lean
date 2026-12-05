-- Prove2me | Definitions.hex_bd.hex_bf.Def_WeilConjectures_Etale_ProLimitCech
-- name    : WeilConjectures_Etale_ProLimitCech
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:47:25.253295+00:00
-- url     : https://prove2.me/theorems/bdbf9105-9dbf-56f3-afed-e683690a265b
-- title:
--   Stages of an object over the limit and the left Kan extension
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map.
--   - `stageFun m l`: for $l:j\to m$ over $m$, the functor taking an étale $E_m$-object to its base change to $E_j$, seen in $Y_{ét}$; `stageTrans` its transition maps.
--   - `kappa p hp m F l`: the comparison from $F$ on stages to the left Kan extension of $F$ along base change to $X_\infty$; every element of the left Kan extension on a quasi-compact quasi-separated object comes from a stage, and elements dying there die at a later stage.
--   - For $G$ injective, stages are Čech-acyclic for every family (`cechAcyclic_stage`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
import Definitions.hex_8c.hex_56.Def_WeilConjectures_Etale_CechTransport
import Definitions.hex_c0.hex_af.Def_WeilConjectures_Etale_EtaleQcqs
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_19.hex_3c.Def_WeilConjectures_Etale_ProLimitSections
import Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stages of an object over the limit and the left Kan extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

lemma exists_lower_bound {C : Type*} [Category C] [IsCofiltered C] {α : Type*} [Finite α]
    (L : α → C) : ∃ l : C, ∀ a, Nonempty (l ⟶ L a) := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image L)
  exact ⟨S, fun a ↦ hS (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Stage

variable (m : I)

/-- The functor sending an étale object over a stage to its base change to a later stage. -/
def stageFun (l : Over m) : (E.obj m).left.Etale ⥤ Y.Etale :=
  smallEtaleBaseChange ((Ed E).map l.hom) ⋙ @etaleMap _ _ (E.obj l.left).hom (E.obj l.left).prop

/-- Transition maps between stage functors. -/
def stageTrans {l₂ l : Over m} (b : l₂ ⟶ l) : stageFun (E := E) m l₂ ⟶ stageFun m l where
  app N := stageHom m N b
  naturality {N' N} g := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change (((smallEtaleBaseChange ((Ed E).map l₂.hom)).map g).left ≫ (stageD m N).map b) ≫
          pullback.fst _ _ = ((stageD m N').map b ≫
            ((smallEtaleBaseChange ((Ed E).map l.hom)).map g).left) ≫ pullback.fst _ _
      rw [Category.assoc, Category.assoc, pbDiagram_map_fst, bc_map_fst, bc_map_fst,
        ← Category.assoc, pbDiagram_map_fst]
    · change (((smallEtaleBaseChange ((Ed E).map l₂.hom)).map g).left ≫ (stageD m N).map b) ≫
          pullback.snd _ _ = ((stageD m N').map b ≫
            ((smallEtaleBaseChange ((Ed E).map l.hom)).map g).left) ≫ pullback.snd _ _
      rw [Category.assoc, Category.assoc, pbDiagram_map_snd, bc_map_snd, ← Category.assoc,
        bc_map_snd, pbDiagram_map_snd]

include hp in

lemma canon_naturality (l : Over m) {N' N : (E.obj m).left.Etale} (g : N' ⟶ N) :
    (smallEtaleBaseChange (c.π.app m)).map g ≫ canon p hp m N l =
      canon p hp m N' l ≫ (smallEtaleBaseChange p).map ((stageFun m l).map g) := by
  apply MorphismProperty.Over.Hom.ext
  have hΦf : ((smallEtaleBaseChange (c.π.app m)).map g).left ≫ pullback.fst N.hom (c.π.app m) =
      pullback.fst N'.hom (c.π.app m) ≫ g.left := bc_map_fst _ g
  have hΦs : ((smallEtaleBaseChange (c.π.app m)).map g).left ≫ pullback.snd N.hom (c.π.app m) =
      pullback.snd N'.hom (c.π.app m) := bc_map_snd _ g
  have hSf : ((stageFun m l).map g).left ≫ pullback.fst N.hom ((Ed E).map l.hom) =
      pullback.fst N'.hom ((Ed E).map l.hom) ≫ g.left := bc_map_fst _ g
  have hSs : ((stageFun m l).map g).left ≫ pullback.snd N.hom ((Ed E).map l.hom) =
      pullback.snd N'.hom ((Ed E).map l.hom) := bc_map_snd _ g
  have huf : ((smallEtaleBaseChange p).map ((stageFun m l).map g)).left ≫
      pullback.fst (stageObj m N l).hom p =
        pullback.fst (stageObj m N' l).hom p ≫ ((stageFun m l).map g).left := bc_map_fst p _
  have hus : ((smallEtaleBaseChange p).map ((stageFun m l).map g)).left ≫
      pullback.snd (stageObj m N l).hom p = pullback.snd (stageObj m N' l).hom p :=
    bc_map_snd p _
  apply pullback.hom_ext
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, Category.assoc,
      Category.assoc, canon_left_fst, huf, ← Category.assoc, canon_left_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pbConeπ_fst, hSf, ← Category.assoc, pbConeπ_fst, hΦf]
    · rw [Category.assoc, Category.assoc, pbConeπ_snd, hSs, pbConeπ_snd, ← Category.assoc, hΦs]
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, Category.assoc,
      Category.assoc, canon_left_snd, hus, canon_left_snd, hΦs]

variable (F : (Y.Etale)ᵒᵖ ⥤ Ab.{u + 1})

/-- The comparison from a presheaf on a stage to the left Kan extension over the limit. -/
def kappa (l : Over m) :
    (stageFun m l).op ⋙ F ⟶ (smallEtaleBaseChange (c.π.app m)).op ⋙
      (smallEtaleBaseChange p).op.lan.obj F where
  app N := ((smallEtaleBaseChange p).op.lanUnit.app F).app (op (stageObj m N.unop l)) ≫
    ((smallEtaleBaseChange p).op.lan.obj F).map (canon p hp m N.unop l).op
  naturality {N N'} g := by
    change F.map ((stageFun m l).map g.unop).op ≫ _ ≫ _ = (_ ≫ _) ≫
      ((smallEtaleBaseChange p).op.lan.obj F).map ((smallEtaleBaseChange (c.π.app m)).map g.unop).op
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, canon_naturality p hp m l g.unop, op_comp,
      Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact ((smallEtaleBaseChange p).op.lanUnit.app F).naturality ((stageFun m l).map g.unop).op

lemma kappa_app (l : Over m) (N : (E.obj m).left.Etale) :
    (kappa p hp m F l).app (op N) =
      ((smallEtaleBaseChange p).op.lanUnit.app F).app (op (stageObj m N l)) ≫
        ((smallEtaleBaseChange p).op.lan.obj F).map (canon p hp m N l).op := rfl

lemma kappa_trans {l₂ l : Over m} (b : l₂ ⟶ l) :
    Functor.whiskerRight (NatTrans.op (stageTrans m b)) F ≫ kappa p hp m F l₂ = kappa p hp m F l := by
  ext N : 2
  change F.map (stageHom m N.unop b).op ≫ _ ≫ _ = _
  rw [kappa_app, ← Category.assoc]
  erw [((smallEtaleBaseChange p).op.lanUnit.app F).naturality (stageHom m N.unop b).op]
  erw [Category.assoc]
  change ((smallEtaleBaseChange p).op.lanUnit.app F).app _ ≫
      ((smallEtaleBaseChange p).op.lan.obj F).map
        ((smallEtaleBaseChange p).map (stageHom m N.unop b)).op ≫
      ((smallEtaleBaseChange p).op.lan.obj F).map (canon p hp m N.unop l₂).op = _
  rw [← Functor.map_comp, ← op_comp, canon_comp]
  rfl

end Stage

section Colim

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (m : I) (F : (Y.Etale)ᵒᵖ ⥤ Ab.{u + 1})
  (N : (E.obj m).left.Etale) [CompactSpace N.left] [QuasiSeparatedSpace N.left]

lemma kappa_eq_ι (l : Over m) :
    (kappa p hp m F l).app (op N) =
      colimit.ι (stageF p hp m N F) (op l) ≫ (lanObjIso hc p hp m N F).inv :=
  (ι_lanObjIso_inv hc p hp m N F l).symm

include hc in

lemma exists_kappa_eq (x : ToType (((smallEtaleBaseChange p).op.lan.obj F).obj
      (op ((smallEtaleBaseChange (c.π.app m)).obj N)))) :
    ∃ (l : Over m) (y : ToType (F.obj (op (stageObj m N l)))), (kappa p hp m F l).app (op N) y = x := by
  obtain ⟨l, y, hy⟩ := Concrete.colimit_exists_rep (stageF p hp m N F)
    ((lanObjIso hc p hp m N F).hom x)
  refine ⟨l.unop, y, ?_⟩
  rw [kappa_eq_ι hc p hp m F N, ConcreteCategory.comp_apply]
  erw [hy]
  exact Iso.hom_inv_id_apply _ _

include hc in

lemma exists_stageHom_eq_zero (l : Over m) (y : ToType (F.obj (op (stageObj m N l))))
    (hy : (kappa p hp m F l).app (op N) y = 0) :
    ∃ (l₂ : Over m) (b : l₂ ⟶ l), F.map (stageHom m N b).op y = 0 := by
  rw [kappa_eq_ι hc p hp m F N, ConcreteCategory.comp_apply] at hy
  have h0 : colimit.ι (stageF p hp m N F) (op l) y = colimit.ι (stageF p hp m N F) (op l) 0 := by
    rw [map_zero, ← Iso.inv_hom_id_apply (lanObjIso hc p hp m N F)
      (colimit.ι (stageF p hp m N F) (op l) y)]
    erw [hy, map_zero]
  obtain ⟨k, f, g, hfg⟩ := (Concrete.colimit_rep_eq_iff_exists (stageF p hp m N F) _ _).mp h0
  refine ⟨k.unop, f.unop, ?_⟩
  have := hfg
  rw [map_zero] at this
  exact this

end Colim

section Acyclic

open Cech

variable (m : I)

lemma mapCochain_comp {C : Type*} [Category C] [HasFiniteWidePullbacks C] {U : C}
    (𝒰 : Family.{u + 1} U) {F₁ F₂ F₃ : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (φ : F₁ ⟶ F₂) (ψ : F₂ ⟶ F₃)
    {n : ℕ} (x : Cochain 𝒰 F₁ n) :
    mapCochain 𝒰 (φ ≫ ψ) n x = mapCochain 𝒰 ψ n (mapCochain 𝒰 φ n x) := rfl

theorem cechAcyclic_stage (l : Over m) {W : (E.obj m).left.Etale} (𝒱 : Family.{u + 1} W)
    (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) [Injective G] :
    CechAcyclic 𝒱 ((stageFun m l).op ⋙ G.obj) := by
  have : Etale (E.obj l.left).hom := (E.obj l.left).prop
  have : Injective ((restr (E.obj l.left).hom).obj G) :=
    Injective.injective_of_adjoint (shriekShAdj (E.obj l.left).hom) G
  have h := cechAcyclic_of_injective (J := smallEtaleSiteTopology (E.obj l.left).left)
    (mapFam (smallEtaleBaseChange ((Ed E).map l.hom)) 𝒱) ((restr (E.obj l.left).hom).obj G)
  exact (cechAcyclic_map_iff (smallEtaleBaseChange ((Ed E).map l.hom)) 𝒱
    ((restr (E.obj l.left).hom).obj G).obj).mpr h

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

end Acyclic

end WeilConjectures.Etale.ProLim


