-- Prove2me | Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
-- name    : WeilConjectures_Etale_ProEtaleLimitKanExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:30.743706+00:00
-- url     : https://prove2.me/theorems/e24a1470-fc93-57e1-a79c-c9292bf6c15a
-- title:
--   Cofiltered limits of étale schemes: stages and Kan extension
-- statement:
--   Let $Y$ be a scheme, $E\colon I\to Y_{\mathrm{et}}$ a small cofiltered diagram, and $c$ a limit cone of the underlying diagram of schemes with apex $Y_\infty$ and structure map $p\colon Y_\infty\to Y$. Fix an index $i$ and an étale scheme $W$ over $E_i$.
--
--   - The **stages** are $W_j=W\times_{E_i}E_j$ for $j\to i$, and $W_\infty=W\times_{E_i}Y_\infty$, which is étale over $Y_\infty$. One has $W_\infty=\varprojlim_jW_j$, and the transition squares between stages are cartesian.
--   - If the transition maps of $E$ are affine, so are those of the stages; if moreover the $E_j$ and $W$ are quasi-compact and quasi-separated, so are the stages.
--   - Under these hypotheses, the functor sending $j\to i$ to the pair ($W_j$, the canonical map $W_\infty\to p^{-1}W_j$) is final in the category of objects of $Y_{\mathrm{et}}$ under which $W_\infty$ lies after base change.
--   - Consequently, for a presheaf $F$ of abelian groups on $Y_{\mathrm{et}}$, the left Kan extension of $F$ along base change by $p$ satisfies $(\operatorname{Lan}F)(W_\infty)\cong\varinjlim_jF(W_j)$.
--
--   The statement concerns presheaves; no sheafification is involved.
-- source:
--   The corresponding statement for sheaves is Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.2 (tag 0EYL), p. 74, and Theorem 51.3 (tag 09YQ), p. 75. The presheaf-level argument given here is not taken from a published text. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cofiltered limits of étale schemes: stages and Kan extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  (E : I ⥤ Y.Etale)

/-- The diagram of schemes underlying a diagram in the small étale site. -/
abbrev Ed : I ⥤ Scheme.{u} := E ⋙ Scheme.Etale.forget Y ⋙ Over.forget Y

variable {E} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Stage

variable (i : I) (W : (E.obj i).left.Etale)

/-- The diagram of schemes `(j ⟶ i) ↦ E j` on the category of indices over `i`. -/
abbrev EdOver : Over i ⥤ Scheme.{u} := Over.forget i ⋙ Ed E

omit [IsCofiltered I] in
lemma EdOver_w {j k : Over i} (a : j ⟶ k) : (EdOver i).map a ≫ (Ed E).map k.hom =
    (Ed E).map j.hom :=
  ((Ed E).map_comp a.left k.hom).symm.trans (congrArg (Ed E).map (Over.w a))

/-- The diagram of stages `(j ⟶ i) ↦ W ×_{E i} E j`. -/
abbrev stageD : Over i ⥤ Scheme.{u} :=
  pbDiagram W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (EdOver_w i)

/-- The cone with apex `W ×_{E i} Y∞` over the diagram of stages. -/
abbrev stageCone : Cone (stageD i W) :=
  pbCone W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (EdOver_w i)
    (c := c.whisker (Over.forget i)) (c.π.app i) (fun j ↦ c.w j.hom)

/-- The fibre product `W ×_{E i} Y∞` is the limit of the stages. -/
def isLimitStage : IsLimit (stageCone (c := c) i W) :=
  have : IsConnected (Over i) := IsCofiltered.isConnected _
  isLimitPbCone W.hom _ _ ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)

end Stage

section BC

variable {X X' : Scheme.{u}} (g : X' ⟶ X)

lemma bc_map_fst {V V' : X.Etale} (t : V' ⟶ V) :
    ((smallEtaleBaseChange g).map t).left ≫ pullback.fst V.hom g =
      pullback.fst V'.hom g ≫ t.left := by
  unfold smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

lemma bc_map_snd {V V' : X.Etale} (t : V' ⟶ V) :
    ((smallEtaleBaseChange g).map t).left ≫ pullback.snd V.hom g = pullback.snd V'.hom g := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

end BC

section StageProps

variable (i : I) (W : (E.obj i).left.Etale)

lemma isPullback_stage_map {j k : Over i} (a : j ⟶ k) :
    IsPullback ((stageD i W).map a) (pullback.snd W.hom ((Ed E).map j.hom))
      (pullback.snd W.hom ((Ed E).map k.hom)) ((EdOver i).map a) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst W.hom ((Ed E).map k.hom)) (h₂₂ := (Ed E).map k.hom)
    (v₁₃ := W.hom) ?_ (pbDiagram_map_snd _ _ _ _ a) (IsPullback.of_hasPullback _ _)
  have h₁ : (stageD i W).map a ≫ pullback.fst W.hom ((Ed E).map k.hom) =
      pullback.fst W.hom ((Ed E).map j.hom) :=
    pbDiagram_map_fst W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (EdOver_w i) a
  have h₂ : (EdOver i).map a ≫ (Ed E).map k.hom = (Ed E).map j.hom := EdOver_w i a
  rw [h₁, h₂]
  exact IsPullback.of_hasPullback _ _

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]

instance isAffineHom_stage_map {j k : Over i} (a : j ⟶ k) : IsAffineHom ((stageD i W).map a) := by
  have : IsAffineHom ((EdOver (E := E) i).map a) := inferInstanceAs (IsAffineHom (E.map a.left).left)
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_stage_map i W a).flip this

variable [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  [CompactSpace W.left] [QuasiSeparatedSpace W.left]

instance compactSpace_stage (j : Over i) : CompactSpace ((stageD i W).obj j) := by
  have : CompactSpace ((𝟭 Scheme).obj W.left) := ‹CompactSpace W.left›
  have : QuasiSeparatedSpace ((Functor.fromPUnit (E.obj i).left).obj W.right) :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj i).left)
  have : QuasiCompact W.hom := quasiCompact_of_compactSpace _
  have : CompactSpace ((Ed E).obj j.left) := inferInstanceAs (CompactSpace (E.obj j.left).left)
  change CompactSpace ↥(pullback W.hom ((Ed E).map j.hom))
  infer_instance

instance quasiSeparatedSpace_stage (j : Over i) : QuasiSeparatedSpace ((stageD i W).obj j) := by
  have : QuasiSeparatedSpace ((𝟭 Scheme).obj W.left) := ‹QuasiSeparatedSpace W.left›
  have : QuasiSeparated W.hom := QuasiSeparated.of_quasiSeparatedSpace _
  have : QuasiSeparatedSpace ((Ed E).obj j.left) :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj j.left).left)
  change QuasiSeparatedSpace ↥(pullback W.hom ((Ed E).map j.hom))
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd W.hom ((Ed E).map j.hom))

end StageProps

section Arrows

variable (i : I) (W : (E.obj i).left.Etale)

/-- A stage, as an object of the small étale site of `Y`. -/
abbrev stageObj (j : Over i) : Y.Etale :=
  @Scheme.Etale.mk _ _ (pullback.snd W.hom ((Ed E).map j.hom) ≫ (E.obj j.left).hom)
    (MorphismProperty.comp_mem (@Etale) _ _
      (MorphismProperty.pullback_snd (P := @Etale) _ _ W.prop) (E.obj j.left).prop)

/-- The transition morphism between two stages, in the small étale site of `Y`. -/
def stageHom {k j : Over i} (a : k ⟶ j) : stageObj i W k ⟶ stageObj i W j :=
  MorphismProperty.Over.homMk ((stageD i W).map a) (by
    change (stageD i W).map a ≫ pullback.snd _ _ ≫ (E.obj j.left).hom =
      pullback.snd _ _ ≫ (E.obj k.left).hom
    rw [← Category.assoc, pbDiagram_map_snd, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (MorphismProperty.Over.w (E.map a.left))) trivial

lemma stageHom_left {k j : Over i} (a : k ⟶ j) : (stageHom i W a).left = (stageD i W).map a := rfl

/-- The limit `W ×_{E i} Y∞` of the stages, as an object of the small étale site of `Y∞`. -/
abbrev limObj : c.pt.Etale := (smallEtaleBaseChange (c.π.app i)).obj W

include hp in
lemma canon_cond (j : Over i) :
    pbConeπ W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (c := c.whisker (Over.forget i))
        (c.π.app i) (fun j ↦ c.w j.hom) j ≫ (stageObj i W j).hom =
      pullback.snd W.hom (c.π.app i) ≫ p := by
  change _ ≫ pullback.snd _ _ ≫ (E.obj j.left).hom = _
  rw [← Category.assoc, pbConeπ_snd, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (hp j.left)

/-- The canonical morphism from the limit of the stages to the base change of a stage along `p`. -/
def canon (j : Over i) : limObj (c := c) i W ⟶ (smallEtaleBaseChange p).obj (stageObj i W j) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pbConeπ W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom)
      (c := c.whisker (Over.forget i)) (c.π.app i) (fun j ↦ c.w j.hom) j)
      (pullback.snd W.hom (c.π.app i)) (canon_cond p hp i W j))
    (pullback.lift_snd _ _ _) trivial

lemma canon_left_fst (j : Over i) :
    (canon p hp i W j).left ≫ pullback.fst (stageObj i W j).hom p =
      pbConeπ W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (c := c.whisker (Over.forget i))
        (c.π.app i) (fun j ↦ c.w j.hom) j :=
  pullback.lift_fst _ _ _

lemma canon_left_snd (j : Over i) :
    (canon p hp i W j).left ≫ pullback.snd (stageObj i W j).hom p =
      pullback.snd W.hom (c.π.app i) :=
  pullback.lift_snd _ _ _

lemma canon_comp {k j : Over i} (a : k ⟶ j) :
    canon p hp i W k ≫ (smallEtaleBaseChange p).map (stageHom i W a) = canon p hp i W j := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · rw [MorphismProperty.Comma.comp_left, Category.assoc, bc_map_fst, ← Category.assoc,
      canon_left_fst, stageHom_left, pbConeπ_comp_map, canon_left_fst]
  · rw [MorphismProperty.Comma.comp_left, Category.assoc, bc_map_snd, canon_left_snd,
      canon_left_snd]

/-- The functor sending an index over `i` to its stage together with the canonical morphism from the limit. -/
def stageArrow : (Over i)ᵒᵖ ⥤ CostructuredArrow (smallEtaleBaseChange p).op (op (limObj (c := c) i W)) where
  obj j := CostructuredArrow.mk (Y := op (stageObj i W j.unop)) (canon p hp i W j.unop).op
  map {j k} a := CostructuredArrow.homMk (stageHom i W a.unop).op (by
    change ((smallEtaleBaseChange p).map (stageHom i W a.unop)).op ≫ (canon p hp i W k.unop).op =
      (canon p hp i W j.unop).op
    rw [← op_comp, canon_comp])
  map_id j := by
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    exact (stageD i W).map_id j.unop
  map_comp a b := by
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    exact (stageD i W).map_comp b.unop a.unop

end Arrows

section Final

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (i : I) (W : (E.obj i).left.Etale) [CompactSpace W.left] [QuasiSeparatedSpace W.left]

/-- The structure morphisms from the stages to `Y`. -/
def stageToY : stageD i W ⟶ (Functor.const (Over i)).obj Y where
  app j := (stageObj i W j).hom
  naturality {_ _} a := (MorphismProperty.Over.w (stageHom i W a)).trans (Category.comp_id _).symm

include hc hp in
lemma stage_exists_fac (U : Y.Etale) (h : limObj (c := c) i W ⟶ (smallEtaleBaseChange p).obj U) :
    ∃ (j : Over i) (g : stageObj i W j ⟶ U),
      canon p hp i W j ≫ (smallEtaleBaseChange p).map g = h := by
  have : Etale U.hom := U.prop
  let a : (limObj (c := c) i W).left ⟶ U.left := h.left ≫ pullback.fst U.hom p
  have ha : (stageCone (c := c) i W).π ≫ stageToY i W =
      (Functor.const _).map (a ≫ U.hom) := by
    ext j
    change pbConeπ W.hom (EdOver i) (fun j ↦ (Ed E).map j.hom) (c := c.whisker (Over.forget i))
        (c.π.app i) (fun j ↦ c.w j.hom) j ≫ (stageObj i W j).hom = (h.left ≫ _) ≫ U.hom
    rw [canon_cond p hp i W j, Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    exact (MorphismProperty.Over.w h).symm
  obtain ⟨j, g, hg, hgY⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (stageD i W) (stageToY i W) U.hom (stageCone (c := c) i W) (isLimitStage hc i W) a ha
  refine ⟨j, MorphismProperty.Over.homMk g hgY trivial, ?_⟩
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · rw [MorphismProperty.Comma.comp_left, Category.assoc, bc_map_fst, ← Category.assoc,
      canon_left_fst]
    exact hg
  · rw [MorphismProperty.Comma.comp_left, Category.assoc, bc_map_snd, canon_left_snd]
    exact (MorphismProperty.Over.w h).symm

include hc hp in
lemma stage_exists_eq {U : Y.Etale} {j : Over i} (g g' : stageObj i W j ⟶ U)
    (hgg' : canon p hp i W j ≫ (smallEtaleBaseChange p).map g =
      canon p hp i W j ≫ (smallEtaleBaseChange p).map g') :
    ∃ (k : Over i) (b : k ⟶ j), stageHom i W b ≫ g = stageHom i W b ≫ g' := by
  have : Etale U.hom := U.prop
  have key : (stageCone (c := c) i W).π.app j ≫ g.left = (stageCone (c := c) i W).π.app j ≫ g'.left := by
    have e (g₀ : stageObj i W j ⟶ U) :
        (canon p hp i W j ≫ (smallEtaleBaseChange p).map g₀).left ≫ pullback.fst U.hom p =
          (stageCone (c := c) i W).π.app j ≫ g₀.left := by
      change ((canon p hp i W j).left ≫ ((smallEtaleBaseChange p).map g₀).left) ≫ _ = _
      rw [Category.assoc, bc_map_fst, ← Category.assoc, canon_left_fst]
      rfl
    exact (e g).symm.trans ((congrArg (fun m ↦ m.left ≫ pullback.fst U.hom p) hgg').trans (e g'))
  obtain ⟨k, b, hb⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (stageD i W) (stageToY i W) U.hom (stageCone (c := c) i W) (isLimitStage hc i W) g.left g'.left
    (MorphismProperty.Over.w g).symm (MorphismProperty.Over.w g').symm key
  exact ⟨k, b, MorphismProperty.Over.Hom.ext hb⟩

include hc in

theorem final_stageArrow : (stageArrow p hp i W).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun d ↦ ?_) (fun {d} {j} s s' ↦ ?_)
  · obtain ⟨j, g, hg⟩ := stage_exists_fac hc p hp i W d.left.unop d.hom.unop
    refine ⟨op j, ⟨CostructuredArrow.homMk g.op ?_⟩⟩
    change ((smallEtaleBaseChange p).map g).op ≫ (canon p hp i W j).op = d.hom
    rw [← op_comp, hg]
    rfl
  · have hs : canon p hp i W j.unop ≫ (smallEtaleBaseChange p).map s.left.unop = d.hom.unop :=
      congrArg Quiver.Hom.unop s.w
    have hs' : canon p hp i W j.unop ≫ (smallEtaleBaseChange p).map s'.left.unop = d.hom.unop :=
      congrArg Quiver.Hom.unop s'.w
    obtain ⟨k, b, hb⟩ := stage_exists_eq hc p hp i W s.left.unop s'.left.unop (hs.trans hs'.symm)
    refine ⟨op k, b.op, ?_⟩
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    exact hb

end Final

section Lan

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (i : I) (W : (E.obj i).left.Etale) [CompactSpace W.left] [QuasiSeparatedSpace W.left]
  (F : (Y.Etale)ᵒᵖ ⥤ Ab.{u + 1})

/-- The diagram of sections of a presheaf over the stages. -/
abbrev stageF : (Over i)ᵒᵖ ⥤ Ab.{u + 1} :=
  stageArrow p hp i W ⋙ CostructuredArrow.proj (smallEtaleBaseChange p).op _ ⋙ F

/-- The value at the limit of the stages of the left Kan extension of a presheaf along base change is the colimit of its sections over the stages. -/
def lanObjIso :
    ((smallEtaleBaseChange p).op.lan.obj F).obj (op (limObj (c := c) i W)) ≅
      colimit (stageF p hp i W F) :=
  have := final_stageArrow hc p hp i W
  (Functor.leftKanExtensionObjIsoColimit _ F _) ≪≫
    (Functor.Final.colimitIso (stageArrow p hp i W) _).symm

lemma ι_lanObjIso_inv (j : Over i) :
    colimit.ι (stageF p hp i W F) (op j) ≫ (lanObjIso hc p hp i W F).inv =
      ((smallEtaleBaseChange p).op.lanUnit.app F).app (op (stageObj i W j)) ≫
        ((smallEtaleBaseChange p).op.lan.obj F).map (canon p hp i W j).op := by
  have := final_stageArrow hc p hp i W
  simp only [lanObjIso, Iso.trans_inv, Iso.symm_inv]
  rw [Functor.Final.ι_colimitIso_hom_assoc]
  exact Functor.ι_leftKanExtensionObjIsoColimit_inv _ F _ _

end Lan

end WeilConjectures.Etale.ProLim


