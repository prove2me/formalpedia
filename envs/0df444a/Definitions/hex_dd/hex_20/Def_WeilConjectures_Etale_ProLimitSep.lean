-- Prove2me | Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep
-- name    : WeilConjectures_Etale_ProLimitSep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:57.221836+00:00
-- url     : https://prove2.me/theorems/dd209cfa-341e-5b40-a9a2-4551022a0e0d
-- title:
--   The left Kan extension along base change to a limit
-- statement:
--   The forgetful functor of abelian groups preserves filtered colimits of the relevant size (instance); a section of a sheaf vanishing on a covering family vanishes. In the limit setting, stage maps compose, and `lanP p F` is the left Kan extension of an abelian sheaf $F$ on $Y_{ét}$ along base change to $X_\infty$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8c.hex_b0.Def_WeilConjectures_Etale_ProLimitDescendedRefinement
import Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The left Kan extension along base change to a limit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

/-- The forgetful functor of abelian groups preserves small filtered colimits. Registered as an instance. -/
instance preservesFilteredColimits_forget_ab :
    PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _

lemma sheaf_eq_zero_of_ofArrows {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (G : Sheaf J AddCommGrpCat.{u + 1}) {U : C} {ι : Type*} {W : ι → C} (f : ∀ α, W α ⟶ U)
    (hf : Sieve.ofArrows W f ∈ J U) (g : ToType (G.obj.obj (op U)))
    (h : ∀ α, G.obj.map (f α).op g = 0) : g = 0 := by
  have hG : Presieve.IsSheaf J (G.obj ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget AddCommGrpCat)).mp G.property)
  have hS := hG _ hf
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  have hc : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat) f
      (fun α ↦ G.obj.map (f α).op g) := by
    intro α β Z g₁ g₂ hg
    change G.obj.map g₁.op (G.obj.map (f α).op g) = G.obj.map g₂.op (G.obj.map (f β).op g)
    rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← ConcreteCategory.comp_apply,
      ← G.obj.map_comp, ← op_comp, ← op_comp, hg]
  obtain ⟨_, -, huniq⟩ := hS _ hc
  refine (huniq g (fun _ ↦ rfl)).trans (huniq 0 (fun α ↦ ?_)).symm
  change G.obj.map (f α).op 0 = G.obj.map (f α).op g
  rw [h α, map_zero]

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

section StageLemmas

variable {i : I} (V : (E.obj i).left.Etale)

lemma stageHom_comp {l₁ l₂ l₃ : Over i} (u : l₁ ⟶ l₂) (v : l₂ ⟶ l₃) :
    stageHom i V (u ≫ v) = stageHom i V u ≫ stageHom i V v := by
  apply MorphismProperty.Over.Hom.ext
  exact (stageD i V).map_comp u v

end StageLemmas

variable (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})

/-- The left Kan extension of a sheaf along base change to the limit. -/
abbrev lanP : (c.pt.Etale)ᵒᵖ ⥤ Ab.{u + 1} := (smallEtaleBaseChange p).op.lan.obj F.obj

section Sep

variable {ι : Type u} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} [∀ α, CompactSpace (V' α).left]
  [∀ α, QuasiSeparatedSpace (V' α).left] (d : ∀ α, DescHom (a α) (V' α) V)

end Sep

end WeilConjectures.Etale.ProLim


