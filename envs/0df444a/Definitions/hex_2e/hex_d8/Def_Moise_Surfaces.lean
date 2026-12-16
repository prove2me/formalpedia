-- Prove2me | Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
-- name    : Moise_Surfaces
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:56:38.739582+00:00
-- url     : https://prove2.me/theorems/2ed8c64a-2539-5fac-9967-c4366614af3d
-- title:
--   Euler characteristic, connected sum, and standard compact surfaces
-- statement:
--   Defines the Euler characteristic `Moise.eulerChar`, the real projective plane `Moise.RealProjectivePlane`, punctured spaces `Moise.PuncturedSpace`, connected sums `Moise.ConnectedSum`, and inductive predicates `Moise.IsOrientableClosedSurface` and `Moise.IsNonOrientableClosedSurface`.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapters 21–22, pp. 148–164.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

/-- The Euler characteristic `χ(K) = ∑_{d=0}^n (-1)^d |{σ ∈ K | dim σ = d}|` of a Euclidean
complex `K` in `ℝⁿ` (primarily used when `K.IsFinite`). -/
noncomputable def eulerChar {n : ℕ} (K : EuclideanComplex n) : ℤ :=
  ∑ d ∈ Finset.range (n + 1),
    ((-1 : ℤ) ^ d) * (({σ ∈ K.simplices | σ.dim = d}.ncard : ℕ) : ℤ)

/-- The real projective plane `ℝP²`, defined as the quotient of `S² ⊂ ℝ³` by antipodal
identification `x ~ -x`. -/
def RealProjectivePlane : Type :=
  Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 = y.1 ∨ x.1 = -y.1)

instance : TopologicalSpace RealProjectivePlane :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- Removing `b` open disks from a topological `2`-manifold `M` given by a family of maps
`D : Fin b → D² → M`. -/
def PuncturedSpace (M : Type*) (b : ℕ)
    (D : Fin b → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M) : Type _ :=
  {x : M // ∀ i : Fin b, x ∉ Set.range (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    D i ⟨y.1, Metric.ball_subset_closedBall y.2⟩)}

instance (M : Type*) [TopologicalSpace M] (b : ℕ)
    (D : Fin b → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M) :
    TopologicalSpace (PuncturedSpace M b D) :=
  inferInstanceAs (TopologicalSpace {_x : M // _})

private lemma sphere_not_mem_ball_image {M : Type*}
    (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M)
    (hφ : Function.Injective φ) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    φ ⟨s.1, Metric.sphere_subset_closedBall s.2⟩ ∉
      Set.range (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        φ ⟨y.1, Metric.ball_subset_closedBall y.2⟩) := by
  rintro ⟨⟨y, hy⟩, heq⟩
  have h1 := congrArg Subtype.val (hφ heq)
  simp only at h1
  have hs : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  rw [h1, hs] at hy'
  exact lt_irrefl 1 hy'

/-- Connected sum of two topological `2`-manifolds `M` and `N` obtained by removing embedded
open `2`-disks `φ₁(B²)` and `φ₂(B²)` and gluing along their boundary circles `S¹`. -/
def ConnectedSum (M N : Type*)
    (φ₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M)
    (φ₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) : Type _ :=
  Quot (fun a b :
    ({x : M // x ∉ Set.range (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      φ₁ ⟨y.1, Metric.ball_subset_closedBall y.2⟩)} ⊕
     {y : N // y ∉ Set.range (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      φ₂ ⟨z.1, Metric.ball_subset_closedBall z.2⟩)}) =>
    ∃ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      a = Sum.inl ⟨φ₁ ⟨s.1, Metric.sphere_subset_closedBall s.2⟩,
        sphere_not_mem_ball_image φ₁ h₁ s⟩ ∧
      b = Sum.inr ⟨φ₂ ⟨s.1, Metric.sphere_subset_closedBall s.2⟩,
        sphere_not_mem_ball_image φ₂ h₂ s⟩)

instance (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (φ₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M)
    (φ₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) :
    TopologicalSpace (ConnectedSum M N φ₁ φ₂ h₁ h₂) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- Inductive predicate asserting that `M` is a standard closed orientable surface of genus `g`:
`g = 0` is `S²`, and `g + 1` is a connected sum of a genus-`g` surface with `T² = S¹ × S¹`. -/
inductive IsOrientableClosedSurface : ℕ → ∀ (M : Type) [TopologicalSpace M], Prop
  | sphere (M : Type) [TopologicalSpace M] :
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      IsOrientableClosedSurface 0 M
  | add_torus (g : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      (hN : IsOrientableClosedSurface g N)
      (φ₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
      (φ₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
         Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (h₁ : Topology.IsEmbedding φ₁) (h₂ : Topology.IsEmbedding φ₂) :
      Nonempty (M ≃ₜ ConnectedSum N _ φ₁ φ₂ h₁.injective h₂.injective) →
      IsOrientableClosedSurface (g + 1) M

/-- Inductive predicate asserting that `M` is a standard closed non-orientable surface of
crosscap number `k ≥ 1`: `k = 1` is `ℝP²`, and `k + 1` adds a connected sum with `ℝP²`. -/
inductive IsNonOrientableClosedSurface : ℕ → ∀ (M : Type) [TopologicalSpace M], Prop
  | rp2 (M : Type) [TopologicalSpace M] :
      Nonempty (M ≃ₜ RealProjectivePlane) →
      IsNonOrientableClosedSurface 1 M
  | add_rp2 (k : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      (hN : IsNonOrientableClosedSurface k N)
      (φ₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
      (φ₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → RealProjectivePlane)
      (h₁ : Topology.IsEmbedding φ₁) (h₂ : Topology.IsEmbedding φ₂) :
      Nonempty (M ≃ₜ ConnectedSum N RealProjectivePlane φ₁ φ₂ h₁.injective h₂.injective) →
      IsNonOrientableClosedSurface (k + 1) M

end Moise


