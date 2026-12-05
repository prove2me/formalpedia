-- Prove2me | Definitions.hex_bd.hex_79.Def_WeilConjectures_Etale_ProLimitGlue
-- name    : WeilConjectures_Etale_ProLimitGlue
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:49.745147+00:00
-- url     : https://prove2.me/theorems/bd790152-c801-5583-bdc6-acb503667f3b
-- title:
--   Pairs of descended morphisms and gluing on the left Kan extension
-- statement:
--   In the limit setting: for two descended morphisms $V_\alpha\to V$, $V_\beta\to V$ and a common stage, `pairS`, `pairW` form their fibre product at that stage, with projections `pairEα`, `pairEβ` (descended morphisms whose composites agree), and `pairDα`, `pairDβ`, `transα`, `transβ` the induced stage maps (quasi-compact quasi-separated, instances). Sections of a sheaf glue along a covering family (`sheaf_glue_of_ofArrows`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pairs of descended morphisms and gluing on the left Kan extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)}

lemma descLim_eq_of_ψ {k j : I} {a a' : k ⟶ j} {V' : (E.obj k).left.Etale}
    {V : (E.obj j).left.Etale} (d : DescHom a V' V) (d' : DescHom a' V' V) (h : d.ψ = d'.ψ) :
    descLim (c := c) d = descLim (c := c) d' := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · rw [descLim_left_fst, descLim_left_fst, h]
  · rw [descLim_left_snd, descLim_left_snd]

section Pair

variable {i : I} {V : (E.obj i).left.Etale} {kα kβ : I} {aα : kα ⟶ i} {aβ : kβ ⟶ i}
  {Vα : (E.obj kα).left.Etale} {Vβ : (E.obj kβ).left.Etale}
  (dα : DescHom aα Vα V) (dβ : DescHom aβ Vβ V) (l₁ : Over i)
  (bα : l₁.left ⟶ kα) (hα : bα ≫ aα = l₁.hom) (bβ : l₁.left ⟶ kβ) (hβ : bβ ≫ aβ = l₁.hom)

/-- The fibre product of two descended stages over a common stage. -/
abbrev pairS : Scheme.{u} :=
  pullback (descStageAt dα l₁ bα hα).left (descStageAt dβ l₁ bβ hβ).left

lemma pair_snd_eq :
    pullback.fst (descStageAt dα l₁ bα hα).left (descStageAt dβ l₁ bβ hβ).left ≫
        pullback.snd Vα.hom ((Ed E).map (Over.mk bα).hom) =
      pullback.snd (descStageAt dα l₁ bα hα).left (descStageAt dβ l₁ bβ hβ).left ≫
        pullback.snd Vβ.hom ((Ed E).map (Over.mk bβ).hom) := by
  rw [← descStageAt_left_snd dα l₁ bα hα, ← descStageAt_left_snd dβ l₁ bβ hβ, ← Category.assoc,
    pullback.condition, Category.assoc]

/-- The fibre product of two descended stages, as an étale object of a stage. -/
abbrev pairW : (E.obj l₁.left).left.Etale :=
  @Scheme.Etale.mk _ _ (pullback.fst (descStageAt dα l₁ bα hα).left (descStageAt dβ l₁ bβ hβ).left ≫
      pullback.snd Vα.hom ((Ed E).map (Over.mk bα).hom))
    (MorphismProperty.comp_mem (@Etale) _ _
      (MorphismProperty.pullback_fst (P := @Etale) _ _ (etale_left _))
      (MorphismProperty.pullback_snd (P := @Etale) _ _ Vα.prop))

/-- The first projection from the fibre product, as a descended morphism. -/
def pairEα : DescHom bα (pairW dα dβ l₁ bα hα bβ hβ) Vα where
  ψ := pullback.fst _ _ ≫ pullback.fst _ _
  w := by
    change _ = (pullback.fst _ _ ≫ pullback.snd _ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
    rfl

/-- The second projection from the fibre product, as a descended morphism. -/
def pairEβ : DescHom bβ (pairW dα dβ l₁ bα hα bβ hβ) Vβ where
  ψ := pullback.snd _ _ ≫ pullback.fst _ _
  w := by
    change _ = (pullback.fst _ _ ≫ pullback.snd _ _) ≫ _
    rw [pair_snd_eq, Category.assoc, Category.assoc, pullback.condition]
    rfl

lemma pair_ψ_comm : ((dα.comp (pairEα dα dβ l₁ bα hα bβ hβ)).ψ) =
    (dβ.comp (pairEβ dα dβ l₁ bα hα bβ hβ)).ψ := by
  change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ dα.ψ = (pullback.snd _ _ ≫ pullback.fst _ _) ≫ dβ.ψ
  rw [Category.assoc, Category.assoc,
    ← descStageGen_left_fst dα (Over.mk bα) l₁ (𝟙 _) (at_cond l₁ bα hα),
    ← descStageGen_left_fst dβ (Over.mk bβ) l₁ (𝟙 _) (at_cond l₁ bβ hβ),
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ pullback.fst V.hom ((Ed E).map l₁.hom)) pullback.condition

lemma pair_comm : descLim (c := c) (dα.comp (pairEα dα dβ l₁ bα hα bβ hβ)) =
    descLim (c := c) (dβ.comp (pairEβ dα dβ l₁ bα hα bβ hβ)) :=
  descLim_eq_of_ψ _ _ (pair_ψ_comm dα dβ l₁ bα hα bβ hβ)

section Compat

variable (r : Over l₁.left) (f : r ⟶ Over.mk (𝟙 l₁.left)) {l₂ : Over i} (v : l₂ ⟶ l₁)
  (cr : l₂.left ⟶ r.left) (hcr : cr ≫ r.hom = v.left)

/-- The stage map induced by the first projection. -/
abbrev pairDα : stageObj l₁.left (pairW dα dβ l₁ bα hα bβ hβ) (Over.mk (𝟙 l₁.left)) ⟶
    stageObj kα Vα (Over.mk bα) :=
  descStageGen (pairEα dα dβ l₁ bα hα bβ hβ) (Over.mk (𝟙 l₁.left)) (Over.mk bα) (𝟙 _) rfl

/-- The stage map induced by the second projection. -/
abbrev pairDβ : stageObj l₁.left (pairW dα dβ l₁ bα hα bβ hβ) (Over.mk (𝟙 l₁.left)) ⟶
    stageObj kβ Vβ (Over.mk bβ) :=
  descStageGen (pairEβ dα dβ l₁ bα hα bβ hβ) (Over.mk (𝟙 l₁.left)) (Over.mk bβ) (𝟙 _) rfl

/-- The transition map of the first descended stage. -/
abbrev transα : stageObj kα Vα (Over.mk (v.left ≫ bα)) ⟶ stageObj kα Vα (Over.mk bα) :=
  stageHom kα Vα (Over.homMk v.left rfl)

/-- The transition map of the second descended stage. -/
abbrev transβ : stageObj kβ Vβ (Over.mk (v.left ≫ bβ)) ⟶ stageObj kβ Vβ (Over.mk bβ) :=
  stageHom kβ Vβ (Over.homMk v.left rfl)

end Compat

end Pair

lemma sheaf_glue_of_ofArrows {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (G : Sheaf J AddCommGrpCat.{u + 1}) {U : C} {ι : Type*} {W : ι → C} (f : ∀ α, W α ⟶ U)
    (hf : Sieve.ofArrows W f ∈ J U) (x : ∀ α, ToType (G.obj.obj (op (W α))))
    (hx : ∀ α β (Z : C) (g₁ : Z ⟶ W α) (g₂ : Z ⟶ W β), g₁ ≫ f α = g₂ ≫ f β →
      G.obj.map g₁.op (x α) = G.obj.map g₂.op (x β)) :
    ∃ s : ToType (G.obj.obj (op U)), ∀ α, G.obj.map (f α).op s = x α := by
  have hG : Presieve.IsSheaf J (G.obj ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget AddCommGrpCat)).mp G.property)
  have hS := hG _ hf
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  obtain ⟨s, hs, -⟩ := hS x (fun α β Z g₁ g₂ h ↦ hx α β Z g₁ g₂ h)
  exact ⟨s, hs⟩

section Glue

variable (hc : IsLimit c) (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

/-- The fibre product of descended stages is quasi-compact. Registered as an instance. -/
instance compactSpace_pairW {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] {kα kβ : I} {aα : kα ⟶ i} {aβ : kβ ⟶ i}
    {Vα : (E.obj kα).left.Etale} {Vβ : (E.obj kβ).left.Etale} [CompactSpace Vα.left]
    [QuasiSeparatedSpace Vα.left] [CompactSpace Vβ.left] [QuasiSeparatedSpace Vβ.left]
    (dα : DescHom aα Vα V) (dβ : DescHom aβ Vβ V) (l₁ : Over i)
    (bα : l₁.left ⟶ kα) (hα : bα ≫ aα = l₁.hom) (bβ : l₁.left ⟶ kβ) (hβ : bβ ≫ aβ = l₁.hom) :
    CompactSpace (pairW dα dβ l₁ bα hα bβ hβ).left := by
  have : CompactSpace (stageObj kα Vα (Over.mk bα)).left := compactSpace_stage kα Vα _
  have : CompactSpace (stageObj kβ Vβ (Over.mk bβ)).left := compactSpace_stage kβ Vβ _
  have : QuasiSeparatedSpace (stageObj i V l₁).left := quasiSeparatedSpace_stage i V _
  have : QuasiCompact (descStageAt dβ l₁ bβ hβ).left := quasiCompact_of_compactSpace _
  change CompactSpace (pairS dα dβ l₁ bα hα bβ hβ)
  infer_instance

/-- The fibre product of descended stages is quasi-separated. Registered as an instance. -/
instance quasiSeparatedSpace_pairW {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] {kα kβ : I} {aα : kα ⟶ i} {aβ : kβ ⟶ i}
    {Vα : (E.obj kα).left.Etale} {Vβ : (E.obj kβ).left.Etale} [CompactSpace Vα.left]
    [QuasiSeparatedSpace Vα.left] [CompactSpace Vβ.left] [QuasiSeparatedSpace Vβ.left]
    (dα : DescHom aα Vα V) (dβ : DescHom aβ Vβ V) (l₁ : Over i)
    (bα : l₁.left ⟶ kα) (hα : bα ≫ aα = l₁.hom) (bβ : l₁.left ⟶ kβ) (hβ : bβ ≫ aβ = l₁.hom) :
    QuasiSeparatedSpace (pairW dα dβ l₁ bα hα bβ hβ).left := by
  have : QuasiSeparatedSpace (stageObj kα Vα (Over.mk bα)).left := quasiSeparatedSpace_stage kα Vα _
  have : QuasiSeparatedSpace (stageObj kβ Vβ (Over.mk bβ)).left := quasiSeparatedSpace_stage kβ Vβ _
  have : QuasiSeparated (descStageAt dβ l₁ bβ hβ).left := QuasiSeparated.of_quasiSeparatedSpace _
  have : QuasiSeparated (pullback.fst (descStageAt dα l₁ bα hα).left
    (descStageAt dβ l₁ bβ hβ).left) := inferInstance
  change QuasiSeparatedSpace (pairS dα dβ l₁ bα hα bβ hβ)
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst _ _)

variable (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
  {ι : Type u} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} [∀ α, CompactSpace (V' α).left]
  [∀ α, QuasiSeparatedSpace (V' α).left] (d : ∀ α, DescHom (a α) (V' α) V)

end Glue

end WeilConjectures.Etale.ProLim


