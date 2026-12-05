-- Prove2me | Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
-- name    : WeilConjectures_Etale_TraceFlatClopenRankHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:58.150467+00:00
-- url     : https://prove2.me/theorems/e4d42837-0410-56f8-874e-ea6f33307fa5
-- title:
--   Ranks of the pieces of a finite flat morphism are locally constant
-- statement:
--   For $p:Z\to Y$ finite, flat and of finite presentation and a finite cover of $Z$ by pairwise disjoint open pieces $P_i$, every point $y$ has an open neighbourhood on which the ranks of all $P_i\to Y$ are constant (`exists_open_constant_rank_of_disjointCover`).
--
--   This is a heavy companion: it holds this statement, which the module's light part leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Theorems.hex_d3.hex_32.Thm_WeilConjectures_Etale_TraceFlat_isClosedImmersion_of_disjointCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ranks of the pieces of a finite flat morphism are locally constant -/

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures.Etale.TraceFlat

theorem exists_open_constant_rank_of_disjointCover {Z Y : Scheme} {I : Type*} [Finite I]
    {P : I → Scheme} (p : Z ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (e : ∀ i, P i ⟶ Z) (he : ∀ i, IsOpenImmersion (e i))
    (cover : ⋃ i, Set.range (e i) = Set.univ)
    (disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j)))
    (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ ∀ y' ∈ U, ∀ i, (e i ≫ p).finrank y' = (e i ≫ p).finrank y := by
  have hr (i : I) : IsOpen ((e i ≫ p).finrank ⁻¹' {(e i ≫ p).finrank y}) := by
    letI : IsOpenImmersion (e i) := he i
    letI : IsClosedImmersion (e i) := isClosedImmersion_of_disjointCover e he cover disjoint i
    exact (e i ≫ p).isLocallyConstant_finrank _
  refine ⟨⟨⋂ i, (e i ≫ p).finrank ⁻¹' {(e i ≫ p).finrank y},
    isOpen_iInter_of_finite hr⟩, Set.mem_iInter.mpr (fun _ ↦ rfl), ?_⟩
  intro y' hy' i
  exact Set.mem_iInter.mp hy' i

end WeilConjectures.Etale.TraceFlat


