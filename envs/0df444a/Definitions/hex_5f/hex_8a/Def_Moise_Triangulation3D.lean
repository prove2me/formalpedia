-- Prove2me | Definitions.hex_5f.hex_8a.Def_Moise_Triangulation3D
-- name    : Moise_Triangulation3D
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:15:21.663351+00:00
-- url     : https://prove2.me/theorems/5f8a77fe-331a-5954-aee8-6f837229183e
-- title:
--   Strongly Positive Functions and Tame / Locally Tame Sets in PL Manifolds
-- statement:
--   Defines strongly positive functions (`IsStronglyPositive`), polyhedra in a complex (`IsPolyhedronIn`), tame sets (`IsTameInManifold`), semi-locally tame sets (`IsSemiLocallyTameIn`), and locally tame sets (`IsLocallyTameIn`).
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 6 & Ch. 35–36

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

/-- A function `φ : X → ℝ` is **strongly positive** (`φ ≫ 0`, Moise, Ch. 6 & 35–36) if every
point of `X` has an open neighborhood on which `φ` is bounded below by a positive constant. -/
def IsStronglyPositive {X : Type*} [TopologicalSpace X] (φ : X → ℝ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, c ≤ φ y

/-- A subset `L ⊆ |K|` is a **polyhedron in `K`** (Moise, Ch. 36) if it is the polyhedron of
a subcomplex of some subdivision `K'` of `K`. -/
def IsPolyhedronIn {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∃ (K' L_K : EuclideanComplex m),
    K'.IsSubdivision K ∧ L_K.simplices ⊆ K'.simplices ∧ L_K.polyhedron = Subtype.val '' L

/-- A subset `L ⊆ |K|` is **tame** in `|K|` (Moise, Ch. 36, p. 258) if there exists a
self-homeomorphism `h : |K| ≃ₜ |K|` such that `h '' L` is a polyhedron in `K`. -/
def IsTameInManifold {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∃ h : K.polyhedron ≃ₜ K.polyhedron, IsPolyhedronIn K (h '' L)

/-- A subset `L ⊆ |K|` is **semi-locally tame** in `|K|` (Moise, Ch. 36, p. 258) if there
exist an open set `U ⊆ |K|` containing `L` and an open embedding `g : U → |K|` such that
`g(L)` is a polyhedron in `K`. -/
def IsSemiLocallyTameIn {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∃ (U : Set K.polyhedron), IsOpen U ∧ L ⊆ U ∧
    ∃ (g : U → K.polyhedron),
      Topology.IsOpenEmbedding g ∧
      IsPolyhedronIn K (g '' {u : U | u.1 ∈ L})

/-- A subset `L ⊆ |K|` is **locally tame** in `|K|` (Moise, Ch. 36, p. 258) if every point
of `L` has a closed neighborhood in `L` that is semi-locally tame in `|K|`. -/
def IsLocallyTameIn {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∀ p : L, ∃ N : Set L, IsClosed N ∧ N ∈ nhds p ∧
    IsSemiLocallyTameIn K (Subtype.val '' N)

end Moise


