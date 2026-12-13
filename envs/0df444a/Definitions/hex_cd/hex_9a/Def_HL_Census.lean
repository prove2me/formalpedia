-- Prove2me | Definitions.hex_cd.hex_9a.Def_HL_Census
-- name    : HL_Census
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:27:19.436073+00:00
-- url     : https://prove2.me/theorems/cd9a066d-87f3-52cf-a20f-6a038ae030bb
-- title:
--   Digraphs, isomorphism classes and induced subgraphs
-- statement:
--   Defines labelled digraphs on $\{0, \dots, k-1\}$ by their arc indicators (`Digraph`), isomorphism of digraphs by a permutation of the nodes (`Isomorphic`, `isoSetoid`), the isomorphism classes (`IsoClass`; 3 dyad types for $k = 2$ and the 16 triad types for $k = 3$), the subgraph induced on a set $K$ of nodes relabelled in increasing order (`induced`), and the class of the induced subgraph of a random digraph (`subgraphClass`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

/-- A labelled digraph on `Fin k`, given by its arc indicators (the diagonal is ignored). -/
abbrev Digraph (k : ℕ) := Fin k → Fin k → Bool

/-- Two digraphs on `Fin k` are isomorphic when some permutation of the nodes maps the arcs of
the first onto the arcs of the second. -/
def Isomorphic {k : ℕ} (A B : Digraph k) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ a b, a ≠ b → A (σ a) (σ b) = B a b

instance isoSetoid (k : ℕ) : Setoid (Digraph k) where
  r := Isomorphic
  iseqv := by
    refine ⟨fun A => ⟨1, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · rintro A B ⟨σ, h⟩
      refine ⟨σ⁻¹, fun a b hab => ?_⟩
      rw [← h _ _ ((σ⁻¹).injective.ne hab)]
      simp
    · rintro A B C ⟨σ, h₁⟩ ⟨τ, h₂⟩
      refine ⟨τ.trans σ, fun a b hab => ?_⟩
      rw [← h₂ a b hab, ← h₁ _ _ (τ.injective.ne hab)]
      rfl

instance (k : ℕ) : DecidableRel (α := Digraph k) (· ≈ ·) := fun A B =>
  inferInstanceAs (Decidable (∃ σ : Equiv.Perm (Fin k), ∀ a b, a ≠ b → A (σ a) (σ b) = B a b))

/-- The isomorphism classes of digraphs on `k` nodes. For `k = 3` these are the 16 triad types
(003, 012, 102, …, 300) of the MAN classification. -/
abbrev IsoClass (k : ℕ) := Quotient (isoSetoid k)

variable {g : ℕ}

/-- The subgraph induced on `K`, relabelled by `Fin k` in increasing order of the nodes
(and the empty digraph when `K` does not have `k` nodes). -/
noncomputable def induced (k : ℕ) (A : Fin g → Fin g → Bool) (K : Finset (Fin g)) :
    Digraph k :=
  if h : #K = k then fun a b => A (K.orderEmbOfFin h a) (K.orderEmbOfFin h b)
  else fun _ _ => false

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The isomorphism class of the `k`-subgraph on `K` of the random digraph `X` at outcome `ω`. -/
noncomputable def subgraphClass (k : ℕ) (X : Ω → Fin g → Fin g → Bool) (ω : Ω)
    (K : Finset (Fin g)) : IsoClass k :=
  ⟦induced k (X ω) K⟧

variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

end HollandLeinhardt


