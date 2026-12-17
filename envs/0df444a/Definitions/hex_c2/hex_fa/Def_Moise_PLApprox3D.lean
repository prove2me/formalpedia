-- Prove2me | Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D
-- name    : Moise_PLApprox3D
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:16:42.114587+00:00
-- url     : https://prove2.me/theorems/c2fa831d-9f70-58b0-b9db-26e45dab5bb3
-- title:
--   Shells, Solid Tori, Endpoint-Free Graphs, and Separation in R^3
-- statement:
--   Defines spherical shells (`IsSphericalShell`), toroidal shells (`IsToroidalShell`), solid tori (`IsSolidTorus`), finite 1-complexes without endpoints (`IsGraphWithoutEndpoints`), and topological separation (`SeparatesIn`).
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 30 & 33

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

/-- A subset `X ⊆ ℝ³` is a **spherical shell** (Moise, Ch. 30, p. 216) if it is homeomorphic
to `S² × [0, 1]`. -/
def IsSphericalShell (X : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1)

/-- A subset `Y ⊆ ℝ³` is a **toroidal shell** (Moise, Ch. 30, p. 217) if it is homeomorphic
to `T² × [0, 1] = (S¹ × S¹) × [0, 1]`. -/
def IsToroidalShell (Y : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Nonempty (Y ≃ₜ
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
     Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × Set.Icc (0 : ℝ) 1)

/-- A subset `S ⊆ ℝ³` is a **solid torus** (Moise, Ch. 30) if it is homeomorphic to `D² × S¹`. -/
def IsSolidTorus (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Nonempty (S ≃ₜ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- A Euclidean complex `K` in `ℝ³` is a **finite 1-complex without endpoints** (Moise, Ch. 33,
p. 228) if `K` is finite, has dimension `≤ 1`, and every vertex belongs to at least two edges. -/
def IsGraphWithoutEndpoints (K : EuclideanComplex 3) : Prop :=
  K.IsFinite ∧
  (∀ σ ∈ K.simplices, σ.dim ≤ 1) ∧
  (∀ v ∈ K.vertices, 2 ≤ {σ ∈ K.simplices | σ.dim = 1 ∧ v ∈ σ.vertices}.ncard)

/-- Two subsets `A, B ⊆ ℝ³` are **separated** by a set `C ⊆ ℝ³` in `X ⊆ ℝ³` (Moise, Ch. 30,
p. 213) if `X \ C` is the union of two disjoint open subsets of `X \ C` containing `A` and `B`
respectively. -/
def SeparatesIn {X : Type*} [TopologicalSpace X] (C A B : Set X) : Prop :=
  Disjoint A C ∧ Disjoint B C ∧
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    A ⊆ U ∧ B ⊆ V ∧ U ∪ V = Cᶜ

end Moise


