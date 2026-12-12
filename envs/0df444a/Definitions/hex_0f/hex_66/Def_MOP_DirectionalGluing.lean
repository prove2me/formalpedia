-- Prove2me | Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing
-- name    : MOP_DirectionalGluing
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T09:53:06.773425+00:00
-- url     : https://prove2.me/theorems/0f66f90f-d590-5550-82c7-3c87163c1fc6
-- title:
--   Directional cycles and local fixed-point supports
-- statement:
--   Recover edges from the non-edge matrix and define fixed-point supports in subcircuits, graphical domination, directionality, partitions into nonempty parts, uniformity of incoming edges from outside, and directional cycle configurations.
-- source:
--   Caitlyn Parmelee, Juliana Londono Alvarez, Carina Curto, Katherine Morrison, Sequential Attractors in Combinatorial Threshold-Linear Networks, arXiv:2107.10244v4 (2022-08-15), https://arxiv.org/html/2107.10244v4 ; SIAM Journal on Applied Dynamical Systems 21(2), 1597-1630, 2022, doi:10.1137/21M1445120. Equation (1), Definitions 1.3, 2.2, 2.3, 2.9; Appendix 6.1 on/off conditions. Uses A=I-W and a zero extension of a local fixed point outside its support. Positive component count is encoded as N+1. The direction predicate uses graphical domination, not fixed-point conclusions.

import Definitions.hex_cc.hex_be.Def_MOP_CTLNGrowth

noncomputable section
open scoped BigOperators

namespace MindUploadOpen.DirectionalGluing

open MindUploadOpen.CTLNGrowth

def Edge {n : ℕ} (B : NonEdgeMatrix n) (u v : Fin n) : Prop :=
  u ≠ v ∧ B v u = false

def FixedSupportIn {n : ℕ} (B : NonEdgeMatrix n) (ε δ θ : ℝ)
    (T σ : Finset (Fin n)) : Prop :=
  σ ⊆ T ∧ ∃ x : Fin n → ℝ,
    (∀ i, i ∉ σ → x i = 0) ∧
    (∀ i ∈ σ, 0 < x i) ∧
    (∀ i ∈ σ, (∑ j ∈ σ, systemMatrix B ε δ i j * x j) = θ) ∧
    (∀ k ∈ T, k ∉ σ → θ ≤ ∑ j ∈ σ, systemMatrix B ε δ k j * x j)

def GraphicalDominates {n : ℕ} (B : NonEdgeMatrix n)
    (σ : Finset (Fin n)) (k j : Fin n) : Prop :=
  (j ∈ σ ∨ k ∈ σ) ∧
    (∀ i ∈ σ, i ≠ j → i ≠ k → Edge B i j → Edge B i k) ∧
    (j ∈ σ → Edge B j k) ∧ (k ∈ σ → ¬ Edge B k j)

def Directional {n : ℕ} (B : NonEdgeMatrix n)
    (ω τ : Finset (Fin n)) : Prop :=
  ω.Nonempty ∧ τ.Nonempty ∧ Disjoint ω τ ∧
    ∀ σ : Finset (Fin n), σ ⊆ ω ∪ τ → ¬ σ ⊆ τ →
      ∃ j ∈ σ ∩ ω, ∃ k ∈ ω ∪ τ, GraphicalDominates B σ k j

def Partition {n N : ℕ} (P : Fin (N + 1) → Finset (Fin n)) : Prop :=
  (∀ i, (P i).Nonempty) ∧ ∀ v : Fin n, ∃! i, v ∈ P i

def nextComponent {N : ℕ} (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨(i.val + 1) % (N + 1), Nat.mod_lt _ (Nat.zero_lt_succ N)⟩

def SimplyEmbedded {n N : ℕ} (B : NonEdgeMatrix n)
    (P : Fin (N + 1) → Finset (Fin n)) : Prop :=
  ∀ i k, k ∉ P i →
    (∀ j ∈ P i, Edge B k j) ∨ (∀ j ∈ P i, ¬ Edge B k j)

def DirectionalCycle {n N : ℕ} (B : NonEdgeMatrix n)
    (P : Fin (N + 1) → Finset (Fin n)) : Prop :=
  Partition P ∧ (∀ i, Directional B (P i) (P (nextComponent i))) ∧
    ∀ u v, Edge B u v → ∃ i,
      u ∈ P i ∪ P (nextComponent i) ∧ v ∈ P i ∪ P (nextComponent i)

end MindUploadOpen.DirectionalGluing


