-- Prove2me | Definitions.hex_5f.hex_ca.Def_WeilConjectures_Etale_ProLimitCoverHeavy
-- name    : WeilConjectures_Etale_ProLimitCoverHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:39.263593+00:00
-- url     : https://prove2.me/theorems/5fca306b-1373-56f8-9ea6-a6cb8baef489
-- title:
--   Joint surjectivity of descended covers persists at later stages
-- statement:
--   In a cofiltered system of schemes, if a finite family of descended morphisms is jointly surjective at some stage, it stays jointly surjective at every later stage (`surjective_of_le`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_ProLimitCover`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   EGA IV₃, §8 (limits of schemes); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_8c.hex_b0.Def_WeilConjectures_Etale_ProLimitDescendedRefinement
import Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_8d.hex_43.Thm_WeilConjectures_Etale_ProLim_isPullback_descStageAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Joint surjectivity of descended covers persists at later stages -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c)

section Family

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  {ι : Type*} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} (d : ∀ α, DescHom (a α) (V' α) V)

lemma surjective_of_le {l₀ l : Over i} (g : l ⟶ l₀) (b'₀ : ∀ α, l₀.left ⟶ k α)
    (h₀ : ∀ α, b'₀ α ≫ a α = l₀.hom)
    (hsurj : ∀ x, ∃ α, x ∈ Set.range (descStageAt (d α) l₀ (b'₀ α) (h₀ α)).left) :
    ∀ x, ∃ α, x ∈ Set.range
      (descStageAt (d α) l (g.left ≫ b'₀ α) (at_cond_trans g (b'₀ α) (h₀ α))).left := by
  intro x
  obtain ⟨α, y, hy⟩ := hsurj ((stageD i V).map g x)
  obtain ⟨z, -, hz⟩ := exists_preimage_of_isPullback
    (isPullback_descStageAt (d α) g (b'₀ α) (h₀ α)) y x hy
  exact ⟨α, z, hz⟩

end Family

end WeilConjectures.Etale.ProLim


