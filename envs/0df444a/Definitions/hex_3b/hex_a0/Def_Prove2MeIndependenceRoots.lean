-- Prove2me | Definitions.hex_3b.hex_a0.Def_Prove2MeIndependenceRoots
-- name    : Prove2MeIndependenceRoots
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:44:12.537359+00:00
-- url     : https://prove2.me/theorems/3ba0a78e-637b-589e-b34e-ebc60765b751
-- title:
--   Brown–Cameron independence-root stability in random graphs — definitions
-- statement:
--   Potential edges are pairs in strictly increasing vertex order. Independence coefficients count vertex subsets of size k containing no edge. The polynomial uses these coefficients. The event probability sums the independent Bernoulli weights of precisely the edge subsets satisfying the event.
-- source:
--   Brown–Cameron, On the Stability of Independence Polynomials, §5, Problem 2; arXiv:1709.08236v1, Conjecture 3.2, https://arxiv.org/abs/1802.02478

import Mathlib

namespace Prove2MeIndependenceRoots

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def possibleEdges (n : ℕ) : Edges n :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

def coefficient {n : ℕ} (E : Edges n) (k : ℕ) : ℕ :=
  ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
    (fun S => ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S))).card

noncomputable def independencePolynomial {n : ℕ} (E : Edges n) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n+1), Polynomial.monomial k (coefficient E k : ℂ)

def HasPositiveRealPartRoot {n : ℕ} (E : Edges n) : Prop :=
  ∃ z : ℂ, 0 < z.re ∧ (independencePolynomial E).IsRoot z

def FailsLogConcavity {n : ℕ} (E : Edges n) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ coefficient E k ^ 2 <
    coefficient E (k-1) * coefficient E (k+1)

noncomputable def eventProbability (n : ℕ) (p : ℝ) (event : Edges n → Prop) : ℝ := by
  classical
  let allowed := possibleEdges n
  exact ∑ E ∈ allowed.powerset.filter event, p^E.card * (1-p)^(allowed.card-E.card)

end Prove2MeIndependenceRoots


