-- Prove2me | Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn
-- name    : Moise_3ManifoldsLoopDehn
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:12:12.872612+00:00
-- url     : https://prove2.me/theorems/eb165ac3-8bce-5d4c-aac9-a7994fe13a96
-- title:
--   Combinatorial 3-Manifolds, Orientability, Two-Sidedness, and PL Singular 2-Cells
-- statement:
--   Defines closed vertex stars (`EuclideanComplex.closedStar`), combinatorial 3-manifolds with boundary (`IsCombinatorial3ManifoldWithBoundary`), 3-dimensional orientability (`IsOrientable3Complex`), two-sidedness (`IsTwoSidedIn`), PL singular 2-cells (`IsPLSingular2Cell`), and boundary-singularity-free maps (`NoBoundarySingularities`).
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 23, 25–27

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

/-- The closed star `St v` of a vertex `v` in a Euclidean complex `K`: the subcomplex consisting
of all simplices of `K` that are faces of some simplex of `K` containing `v`. -/
def EuclideanComplex.closedStar {n : ℕ} (K : EuclideanComplex n)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanComplex n where
  simplices := {τ ∈ K.simplices | ∃ σ ∈ K.simplices, v ∈ σ.vertices ∧ τ.IsFace σ}
  locallyFinite := fun x => by
    obtain ⟨U, hU, hfin⟩ := K.locallyFinite x
    refine ⟨U, hU, ?_⟩
    have hsub : {τ : {τ ∈ K.simplices | ∃ σ ∈ K.simplices, v ∈ σ.vertices ∧ τ.IsFace σ} |
        (τ.1.carrier ∩ U).Nonempty} ⊆
        Subtype.val ⁻¹' {τ : Simplex n | τ ∈ K.simplices ∧ (τ.carrier ∩ U).Nonempty} := by
      intro τ hτ
      exact ⟨τ.2.1, hτ⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.preimage Subtype.val_injective.injOn ?_
    have hmap : {τ : Simplex n | τ ∈ K.simplices ∧ (τ.carrier ∩ U).Nonempty} =
        Subtype.val '' {τ : K.simplices | (τ.1.carrier ∩ U).Nonempty} := by
      ext τ
      simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [hmap]
    exact hfin.image Subtype.val
  face_closed := by
    intro τ ρ ⟨hτK, σ, hσK, hv, hτσ⟩ hρτ
    exact ⟨K.face_closed hτK hρτ, σ, hσK, hv, Finset.Subset.trans hρτ hτσ⟩
  inter_face := by
    intro τ₁ τ₂ ⟨h₁K, σ₁, hσ₁, hv₁, hτ₁⟩ ⟨h₂K, _⟩ hne
    obtain ⟨ρ, hρK, hρ₁, hρ₂, hρcar⟩ := K.inter_face h₁K h₂K hne
    exact ⟨ρ, ⟨hρK, σ₁, hσ₁, hv₁, Finset.Subset.trans hρ₁ hτ₁⟩, hρ₁, hρ₂, hρcar⟩

/-- A Euclidean complex `K` is a **combinatorial 3-manifold with boundary** (Moise, Ch. 23) if
every vertex's closed star is a combinatorial 3-cell. -/
def IsCombinatorial3ManifoldWithBoundary {m : ℕ} (K : EuclideanComplex m) : Prop :=
  ∀ v ∈ K.vertices, IsCombinatorialCell 3 (K.closedStar v)

/-- A Euclidean complex `K` is **orientable** in dimension 3 (Moise, Ch. 23) if one can assign
a vertex ordering (orientation) to every 3-simplex of `K` such that any two 3-simplices sharing
a 2-face induce opposite orientations on that 2-face. -/
def IsOrientable3Complex {m : ℕ} (K : EuclideanComplex m) : Prop :=
  ∃ orient : ∀ σ ∈ K.simplices, σ.dim = 3 → (Fin 4 ≃ σ.vertices),
    ∀ (σ₁ : Simplex m) (h₁ : σ₁ ∈ K.simplices) (hd₁ : σ₁.dim = 3)
      (σ₂ : Simplex m) (h₂ : σ₂ ∈ K.simplices) (hd₂ : σ₂.dim = 3)
      (τ : Simplex m), τ ∈ K.simplices → τ.dim = 2 → τ.IsFace σ₁ → τ.IsFace σ₂ → σ₁ ≠ σ₂ →
      ∀ (π₁ π₂ : Equiv.Perm (Fin 4)),
        (orient σ₁ h₁ hd₁ (π₁ 0)).1 ∉ τ.vertices →
        (orient σ₂ h₂ hd₂ (π₂ 0)).1 ∉ τ.vertices →
        (∀ k : Fin 3,
          (orient σ₁ h₁ hd₁ (π₁ k.succ)).1 = (orient σ₂ h₂ hd₂ (π₂ k.succ)).1) →
        Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ = -1

/-- A submanifold `M₂ ⊆ M₃` is **two-sided** in `M₃` (Moise, Ch. 26, p. 189) if `M₂` separates
every sufficiently small connected open neighborhood of `M₂` in `M₃`. -/
def IsTwoSidedIn {X : Type*} [TopologicalSpace X] (M₂ : Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ M₂ ⊆ V ∧
    ∀ W : Set X, IsOpen W → M₂ ⊆ W → W ⊆ V → IsConnected W → ¬ IsConnected (W \ M₂)

/-- A **PL singular 2-cell** in a triangulated 3-manifold `K` (Moise, Ch. 25 & 27): a PL map
from a 2-simplex `Δ` (and its faces) into `|K|`. -/
def IsPLSingular2Cell {m : ℕ} (K : EuclideanComplex m)
    (Δ : EuclideanComplex 2) (f : Δ.polyhedron → K.polyhedron) : Prop :=
  (∃ σ : Simplex 2, σ.dim = 2 ∧ Δ.simplices = {τ : Simplex 2 | τ.IsFace σ}) ∧
  IsPLMap Δ K f

/-- A PL singular 2-cell `f : |Δ| → |K|` has **no singularities on its boundary** (Moise, Ch. 27)
if `f` is injective on `∂Δ` and `f(Int Δ)` is disjoint from `f(∂Δ)`. -/
def NoBoundarySingularities {m : ℕ} (K : EuclideanComplex m)
    (Δ : EuclideanComplex 2) (f : Δ.polyhedron → K.polyhedron) : Prop :=
  let bd : Set Δ.polyhedron := {x | x.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier}
  Set.InjOn f bd ∧ Disjoint (f '' bd) (f '' bdᶜ)

end Moise


