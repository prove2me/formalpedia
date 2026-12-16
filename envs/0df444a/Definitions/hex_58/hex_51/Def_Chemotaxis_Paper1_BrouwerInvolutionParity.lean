-- Prove2me | Definitions.hex_58.hex_51.Def_Chemotaxis_Paper1_BrouwerInvolutionParity
-- name    : Chemotaxis_Paper1_BrouwerInvolutionParity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:51.324747+00:00
-- url     : https://prove2.me/theorems/5851555f-00b5-590c-ac46-420a5a34e330
-- title:
--   Nontrivial Step Transpositions and Even Cardinality
-- statement:
--   For any permutation $\sigma$ of $\{0,\ldots,n-1\}$ and any distinct indices $a,b$ in that set, right composition with their transposition changes the permutation
--   $$
--   \sigma\circ(a\,b)\ne\sigma.
--   $$
--   A separate finite-set fact states that if $S$ is finite and $g$ sends every element of $S$ back into $S$, with $g(x)\ne x$ and $g(g(x))=x$ for every $x\in S$, then
--   $$
--   \lvert S\rvert\equiv 0\pmod 2.
--   $$
--
--   The transposition fact verifies that swapping distinct step indices gives a different ordering. The finite-set fact gives evenness once a collection of incidences is equipped with a fixed-point-free involution.
-- source:
--   Chemotaxis/Paper1/BrouwerInvolutionParity.lean, lines 52-81, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Set Finset Filter Topology
/-- The partner permutation differs from `σ`: an adjacent transposition `swap a b` with
`a ≠ b` is nontrivial, so `σ * swap a b ≠ σ`. -/
theorem partnerPerm_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    σ * Equiv.swap a b ≠ σ := by
  intro h
  have hone : Equiv.swap a b = (1 : Equiv.Perm (Fin n)) := by
    have h2 : σ * Equiv.swap a b = σ * 1 := by rw [mul_one]; exact h
    exact mul_left_cancel h2
  have : Equiv.swap a b a = a := by rw [hone]; rfl
  rw [Equiv.swap_apply_left] at this
  exact hab this.symm
/-- **A Finset closed under a fixed-point-free involution has even cardinality.**  Sums the
constant `1 : ZMod 2` over `s`, pairing each `a` with `g a`: `1 + 1 = 0`, so the total — which
is `(s.card : ZMod 2)` — vanishes, i.e. `s.card` is even. -/
theorem _root_.Decidable.even_card_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (g : ∀ a ∈ s, α)
    (hne : ∀ a ha, g a ha ≠ a) (g_mem : ∀ a ha, g a ha ∈ s)
    (hinv : ∀ a ha, g (g a ha) (g_mem a ha) = a) : Even s.card := by
  have hsum : ∑ _x ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution g (fun a ha => by decide) (fun a ha _ => hne a ha) g_mem hinv
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hsum
end Chemotaxis.Paper1
end


