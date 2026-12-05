-- Prove2me | Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
-- name    : FiniteFields_Etale_FiniteEtaleRefinement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:36:45.777417+00:00
-- url     : https://prove2.me/theorems/e2e282d8-cdaf-56e1-a5b9-10512fceaa6d
-- title:
--   Finite simultaneous refinement of étale coverings
-- statement:
--   Let $X$ be a scheme, $U$ an étale $X$-scheme, and $f\colon F\to G$ a morphism of presheaves of abelian groups on the small étale site of $X$.
--
--   - A finite intersection of covering sieves of an object of the small étale site is a covering sieve.
--   - **Sections.** If $f$ is locally surjective and $s_1,\dots,s_n\in G(U)$, there is a jointly surjective family of étale morphisms $\{U_j\to U\}$ of étale $X$-schemes such that every $s_k|_{U_j}$ is the image under $f$ of a section of $F$ over $U_j$.
--   - **Equalities.** If $f$ is locally injective and $x_k,y_k\in F(U)$ ($k=1,\dots,n$) satisfy $f(x_k)=f(y_k)$, there is such a family on which $x_k|_{U_j}=y_k|_{U_j}$ for all $k$ and $j$.
--
--   These statements turn finitely many sieve-theoretic local conditions into one explicit étale covering by schemes.
-- source:
--   Elementary properties of Grothendieck topologies; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 64.1 (tag 03RU), p. 100, for the context of locally constant sheaves. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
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
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite simultaneous refinement of étale coverings -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

private theorem finite_iInf_covering
    {X : Scheme.{u}} {U : SmallEtaleSite X} {ι : Type*} [Finite ι]
    (R : ι → Sieve U) (hR : ∀ i, R i ∈ smallEtaleSiteTopology X U) :
    (⨅ i, R i) ∈ smallEtaleSiteTopology X U := by
  apply InfClosed.iInf_mem
  · intro A hA B hB
    exact (smallEtaleSiteTopology X).intersection_covering hA hB
  · exact (smallEtaleSiteTopology X).top_mem U
  · exact hR

theorem finiteLocalSectionRefinement
    {X : Scheme.{u}} {U : SmallEtaleSite X} {ι : Type*} [Finite ι]
    {F G : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1}} (f : F ⟶ G)
    [Presheaf.IsLocallySurjective (smallEtaleSiteTopology X) f]
    (s : ι → ToType (G.obj (op U))) :
    ∃ (𝒰 : Scheme.Cover.{u}
        (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) U.left)
      (h𝒰 : 𝒰.Over X) (p : ∀ j, AlgebraicGeometry.Etale (𝒰.X j ↘ X)),
      letI := h𝒰
      ∀ j i, ∃ t : ToType
          (F.obj (op ((𝒰.X j).asOverProp X (p j)))),
        f.app _ t = G.map ((𝒰.f j).asOverProp X).op (s i) := by
  let R : ι → Sieve U := fun i ↦ Presheaf.imageSieve f (s i)
  have hR (i : ι) : R i ∈ smallEtaleSiteTopology X U :=
    Presheaf.imageSieve_mem (smallEtaleSiteTopology X) f (s i)
  have hInf : (⨅ i, R i) ∈ smallEtaleSiteTopology X U :=
    finite_iInf_covering R hR
  obtain ⟨𝒰, h𝒰, p, hle⟩ :=
    (AlgebraicGeometry.Scheme.mem_smallGrothendieckTopology U (⨅ i, R i)).1 hInf
  refine ⟨𝒰, h𝒰, p, ?_⟩
  letI := h𝒰
  intro j i
  let g : (𝒰.X j).asOverProp X (p j) ⟶ U := (𝒰.f j).asOverProp X
  have hall : (⨅ i, R i) g := hle _ _ ⟨j⟩
  have hi : R i g := (iInf_le R i) g hall
  exact ⟨Presheaf.localPreimage f (s i) g hi,
    Presheaf.app_localPreimage f (s i) g hi⟩

theorem finiteLocalEqualityRefinement
    {X : Scheme.{u}} {U : SmallEtaleSite X} {κ : Type*} [Finite κ]
    {F G : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1}} (f : F ⟶ G)
    [Presheaf.IsLocallyInjective (smallEtaleSiteTopology X) f]
    (x y : κ → ToType (F.obj (op U)))
    (hxy : ∀ k, f.app _ (x k) = f.app _ (y k)) :
    ∃ (𝒰 : Scheme.Cover.{u}
        (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) U.left)
      (h𝒰 : 𝒰.Over X) (p : ∀ j, AlgebraicGeometry.Etale (𝒰.X j ↘ X)),
      letI := h𝒰
      ∀ j k,
        F.map ((𝒰.f j).asOverProp (hX := p j) (hY := U.prop) X).op (x k) =
          F.map ((𝒰.f j).asOverProp (hX := p j) (hY := U.prop) X).op (y k) := by
  let R : κ → Sieve U := fun k ↦ Presheaf.equalizerSieve (x k) (y k)
  have hR (k : κ) : R k ∈ smallEtaleSiteTopology X U :=
    Presheaf.equalizerSieve_mem (smallEtaleSiteTopology X) f (x k) (y k) (hxy k)
  have hInf : (⨅ k, R k) ∈ smallEtaleSiteTopology X U :=
    finite_iInf_covering R hR
  obtain ⟨𝒰, h𝒰, p, hle⟩ :=
    (AlgebraicGeometry.Scheme.mem_smallGrothendieckTopology U (⨅ k, R k)).1 hInf
  refine ⟨𝒰, h𝒰, p, ?_⟩
  letI := h𝒰
  intro j k
  let g : (𝒰.X j).asOverProp X (p j) ⟶ U := (𝒰.f j).asOverProp X
  have hall : (⨅ k, R k) g := hle _ _ ⟨j⟩
  exact (iInf_le R k) g hall

end FiniteFields.Etale


