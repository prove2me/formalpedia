-- Prove2me | Definitions.hex_74.hex_8a.Def_Prove2MeMaTangMixedGroupThreshold
-- name    : Prove2MeMaTangMixedGroupThreshold
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:48.095854+00:00
-- url     : https://prove2.me/theorems/748ace75-d305-5213-bcc8-60e633adff33
-- title:
--   The bounded-error random subset-sum threshold on the mixed binary–ternary group — definitions
-- statement:
--   The mixed group has componentwise addition modulo two and modulo three. A sample is an unordered set of k distinct elements, each equally likely. Its subset sums include the empty sum. The threshold is the least k giving at least one-half success probability.
-- source:
--   Ma and Tang, Problem 4.1, mixed-group bounded-error refinement, https://arxiv.org/html/2602.05768v2#S4

import Mathlib

namespace Prove2MeMaTangMixedGroupThreshold

abbrev Mixed (d : ℕ) := (Fin d → ZMod 2) × ZMod 3

def Covers {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ x : G, ∃ B : Finset G, B ⊆ A ∧ (∑ y ∈ B, y)=x

noncomputable def successFraction (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) : ℝ :=
  (Set.ncard {A : Finset G | A.card=k ∧ Covers A} : ℝ)/(Fintype.card G).choose k

noncomputable def threshold (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {k | k ≤ Fintype.card G ∧ (1/2 : ℝ) ≤ successFraction G k}

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

end Prove2MeMaTangMixedGroupThreshold


