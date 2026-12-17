-- Prove2me | Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
-- name    : BorsukRetractsDefs
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:12.868474+00:00
-- url     : https://prove2.me/theorems/857b299a-0d7c-53f9-aeda-ab938bbdac2f
-- title:
--   Borsuk Theory of Retracts: Core Definitions (Chapters I–III)
-- statement:
--   Core topological and metric definitions for Borsuk’s *Theory of Retracts* (Chapters I–III): retractions (`IsRetraction`), retracts (`IsRetract`), neighborhood retracts (`IsNeighborhoodRetract`), $r$-maps (`IsRMap`), $r$-domination (`RDominates`), $r$-equivalence (`REquiv`), the fixed-point property (`HasFixedPointProperty`), absolute (neighborhood) extensors (`IsAE`, `IsANE`), absolute (neighborhood) retracts (`IsAR`, `IsANR`), and the metrizable / compact metrizable classes (`ClassMetrizable`, `ClassCompactMetrizable`).
-- source:
--   Karol Borsuk, Theory of Retracts, Monografie Matematyczne Vol. 44, PWN, 1967, Chapters I–III.

import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Basic

/-!
# Borsuk's *Theory of Retracts* — Phase 1 Core Definitions (Chapters I–III)

Draft definitions for a Prove2Me mission formalizing Karol Borsuk's *Theory of Retracts* (1967).
-/

namespace BorsukRetracts

section ChapterI

/-- A continuous map `r : C(X, A)` is a retraction onto `A : Set X` if `r` fixes every point of `A`. -/
def IsRetraction {X : Type*} [TopologicalSpace X] (A : Set X) (r : C(X, A)) : Prop :=
  ∀ a : A, r a = a

/-- `A : Set X` is a retract of `X` if there exists a retraction `r : C(X, A)`. -/
def IsRetract {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ r : C(X, A), IsRetraction A r

/-- `A : Set X` is a neighborhood retract of `X` if `A` is a retract of some open neighborhood `U` of `A`. -/
def IsNeighborhoodRetract {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ ∃ hU : A ⊆ U, ∃ r : C(U, A), ∀ a : A, r ⟨a.1, hU a.2⟩ = a

/-- A continuous map `f : C(X, Y)` is an `r`-map if it admits a continuous right inverse `g : C(Y, X)`. -/
def IsRMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), ∀ y : Y, f (g y) = y

/-- `X` `r`-dominates `Y` (`X ≥_r Y`) if there exists an `r`-map from `X` to `Y`. -/
def RDominates (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ f : C(X, Y), IsRMap f

/-- `X` and `Y` are `r`-equivalent (`X =_r Y`) if each `r`-dominates the other. -/
def REquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  RDominates X Y ∧ RDominates Y X

/-- A topological space `X` has the fixed-point property if every continuous self-map has a fixed point. -/
def HasFixedPointProperty (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : C(X, X), ∃ x : X, f x = x

end ChapterI

section ChapterIII

universe u v

/-- A space `Y` is an absolute extensor for a class `K` of topological spaces (in universe `u`)
if every continuous map from a closed subset `A` of any `X ∈ K` into `Y` extends to `X`. -/
def IsAE (K : ∀ (X : Type u), [TopologicalSpace X] → Prop)
    (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], K X →
    ∀ (A : Set X), IsClosed A → ∀ f : C(A, Y),
      ∃ F : C(X, Y), ∀ a : A, F a = f a

/-- A space `Y` is an absolute neighborhood extensor for a class `K` of topological spaces (in universe `u`)
if every continuous map from a closed subset `A` of any `X ∈ K` into `Y` extends to an open neighborhood of `A`. -/
def IsANE (K : ∀ (X : Type u), [TopologicalSpace X] → Prop)
    (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], K X →
    ∀ (A : Set X), IsClosed A → ∀ f : C(A, Y),
      ∃ U : Set X, IsOpen U ∧ ∃ hU : A ⊆ U, ∃ F : C(U, Y), ∀ a : A, F ⟨a.1, hU a.2⟩ = f a

/-- A space `Y` is an absolute retract for a class `K` (`AR(K)`) if `Y ∈ K` and for every
closed embedding of `Y` into `X ∈ K`, the image is a retract of `X`. -/
def IsAR (K : ∀ (X : Type u), [TopologicalSpace X] → Prop)
    (Y : Type u) [TopologicalSpace Y] : Prop :=
  K Y ∧ ∀ (X : Type u) [TopologicalSpace X], K X →
    ∀ (e : Y → X), Topology.IsClosedEmbedding e → IsRetract (Set.range e)

/-- A space `Y` is an absolute neighborhood retract for a class `K` (`ANR(K)`) if `Y ∈ K` and for every
closed embedding of `Y` into `X ∈ K`, the image is a neighborhood retract of `X`. -/
def IsANR (K : ∀ (X : Type u), [TopologicalSpace X] → Prop)
    (Y : Type u) [TopologicalSpace Y] : Prop :=
  K Y ∧ ∀ (X : Type u) [TopologicalSpace X], K X →
    ∀ (e : Y → X), Topology.IsClosedEmbedding e → IsNeighborhoodRetract (Set.range e)

/-- The class `𝔐` of metrizable spaces (`PseudoMetrizableSpace` + `T2Space`). -/
def ClassMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  TopologicalSpace.PseudoMetrizableSpace X ∧ T2Space X

/-- The class `ℭ` of compact metrizable spaces. -/
def ClassCompactMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ClassMetrizable X ∧ CompactSpace X

end ChapterIII

end BorsukRetracts


