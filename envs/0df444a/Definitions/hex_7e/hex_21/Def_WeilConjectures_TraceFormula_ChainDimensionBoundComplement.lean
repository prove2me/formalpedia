-- Prove2me | Definitions.hex_7e.hex_21.Def_WeilConjectures_TraceFormula_ChainDimensionBoundComplement
-- name    : WeilConjectures_TraceFormula_ChainDimensionBoundComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:45:24.236786+00:00
-- url     : https://prove2.me/theorems/7e213bbc-ae0e-580a-b6f5-2d2dafb5f607
-- title:
--   Dimension bounds for closed subsets of a noetherian space
-- statement:
--   For a topological space $X$ and `DimLT Z d` (every chain of irreducible closed subsets of $Z$ has length $<d$):
--   - `dimLT_univ_of_le`: if the Krull dimension of $X$ is at most $n$, then `DimLT univ (n+1)`;
--   - `eq_empty_of_dimLT_zero`: a closed $Z$ with `DimLT Z 0` is empty;
--   - `dimLT_inter`: if $Z$ is covered by finitely many irreducible closed $T\subset Z$, none contained in $F$, and `DimLT Z (d+1)`, then `DimLT (Z ∩ F) d`;
--   - `exists_points_dimLT`: in a noetherian space, for closed $Z$ there is a finite set $P$ such that every $F$ avoiding $P$ cuts the dimension bound of $Z$ by one.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Definitions.hex_ba.hex_92.Def_WeilConjectures_TraceFormula_ChainDimensionBound

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Dimension bounds for closed subsets of a noetherian space -/

open TopologicalSpace Order

namespace WeilConjectures.TraceFormula.NoetherProj

variable {X : Type*} [TopologicalSpace X]

lemma dimLT_univ_of_le {n : ℕ} (h : topologicalKrullDim X ≤ n) :
    DimLT (Set.univ : Set X) (n + 1) := by
  intro p _
  have h1 : (p.length : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := (LTSeries.length_le_krullDim p).trans h
  have h2 : p.length ≤ n := by exact_mod_cast h1
  omega

lemma eq_empty_of_dimLT_zero {Z : Set X} (hZ : IsClosed Z) (h : DimLT Z 0) : Z = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  let T : IrreducibleCloseds X := ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
  have := h (RelSeries.singleton _ T) (closure_minimal (Set.singleton_subset_iff.2 hz) hZ)
  simp at this

theorem dimLT_inter {Z F : Set X} {d : ℕ} (hd : DimLT Z (d + 1)) (S : Finset (Set X))
    (hS : ∀ T ∈ S, IsClosed T ∧ IsIrreducible T) (hSZ : ∀ T ∈ S, T ⊆ Z) (hcov : Z ⊆ ⋃₀ ↑S)
    (hSF : ∀ T ∈ S, ¬ T ⊆ F) : DimLT (Z ∩ F) d := by
  intro p hp
  have hirr : IsIrreducible (p.last : Set X) := p.last.isIrreducible'
  obtain ⟨T, hT, hlT⟩ := isIrreducible_iff_sUnion_isClosed.1 hirr S (fun T hT ↦ (hS T hT).1)
    ((hp.trans Set.inter_subset_left).trans hcov)
  let T' : IrreducibleCloseds X := ⟨T, (hS T hT).2, (hS T hT).1⟩
  have hlt : p.last < T' := by
    refine lt_of_le_of_ne hlT fun h ↦ hSF T hT ?_
    have : (p.last : Set X) = T := congrArg (fun s : IrreducibleCloseds X ↦ (s : Set X)) h
    rw [← this]
    exact hp.trans Set.inter_subset_right
  have := hd (p.snoc T' hlt) (by rw [RelSeries.last_snoc]; exact hSZ T hT)
  simp only [RelSeries.snoc_length] at this
  omega

theorem exists_points_dimLT [NoetherianSpace X] {Z : Set X} (hZ : IsClosed Z) :
    ∃ P : Set X, P.Finite ∧ ∀ F : Set X, (∀ y ∈ P, y ∉ F) → ∀ d, DimLT Z (d + 1) →
      DimLT (Z ∩ F) d := by
  classical
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  lift S to Finset (Set X) using hSf
  choose pt hpt using fun T : (S : Set (Set X)) ↦ (hSi T.1 T.2).nonempty
  refine ⟨Set.range pt, Set.finite_range pt, fun F hF d hd ↦ ?_⟩
  exact dimLT_inter hd S (fun T hT ↦ ⟨hSc T hT, hSi T hT⟩)
    (fun T hT ↦ hSU ▸ Set.subset_sUnion_of_mem hT) hSU.le
    (fun T hT h ↦ hF (pt ⟨T, hT⟩) ⟨_, rfl⟩ (h (hpt ⟨T, hT⟩)))

end WeilConjectures.TraceFormula.NoetherProj


