-- Prove2me | Definitions.hex_fe.hex_b5.Def_WeilConjectures_Etale_Disjoint
-- name    : WeilConjectures_Etale_Disjoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:49.971982+00:00
-- url     : https://prove2.me/theorems/feb5fa5c-95dd-5d2f-bd1a-044195ea0b18
-- title:
--   Sections of a sheaf on a disjoint union in the small étale site
-- statement:
--   If monomorphisms $f_j:W_j\to N$ in the small étale site of $X$ cover $N$ and are pairwise disjoint, then for every sheaf $H$ the restriction $H(N)\to\prod_jH(W_j)$ is bijective (`bijective_restrict_of_disjoint`).
-- source:
--   Standard (sheaf axiom for a disjoint cover); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of a sheaf on a disjoint union in the small étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}} {N : X.Etale} {ι : Type*} {W : ι → X.Etale} (f : ∀ j, W j ⟶ N)

theorem bijective_restrict_of_disjoint {P : X.Etaleᵒᵖ ⥤ Type*}
    (hP : Presieve.IsSheaf (Scheme.smallEtaleTopology X) P)
    (hcov : ⋃ j, Set.range (f j).left = Set.univ) (hmono : ∀ j, Mono (f j))
    (hdisj : ∀ i j, i ≠ j → ∀ (Y : X.Etale) (a : Y ⟶ W i) (b : Y ⟶ W j),
      a ≫ f i = b ≫ f j → IsEmpty Y.left) :
    Function.Bijective (fun s : P.obj (op N) ↦ fun j ↦ P.map (f j).op s) := by
  have hS := hP _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).2 hcov)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  have hcomp : ∀ t : ∀ j, P.obj (op (W j)), Presieve.Arrows.Compatible P f t := by
    intro t i j Y a b hab
    by_cases hij : i = j
    · subst hij
      have := (hmono i).right_cancellation a b hab
      subst this
      rfl
    · have := hdisj i j hij Y a b hab
      exact (subsingleton_of_isEmpty hP Y).elim _ _
  refine ⟨fun s t hst ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨c, -, hc⟩ := hS (fun j ↦ P.map (f j).op s) (hcomp _)
    exact (hc s (fun _ ↦ rfl)).trans (hc t (fun j ↦ (congr_fun hst j).symm)).symm
  · obtain ⟨c, hc, -⟩ := hS t (hcomp t)
    exact ⟨c, funext hc⟩

end WeilConjectures.Etale


