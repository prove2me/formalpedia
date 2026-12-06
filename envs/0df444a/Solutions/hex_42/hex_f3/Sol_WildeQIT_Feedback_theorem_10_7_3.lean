-- Prove2me | solution 1 for WildeQIT.Feedback.theorem_10_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:57:13.526019+00:00
-- url     : https://prove2.me/submissions/092b13ec-16c2-4d6e-b38d-16a8307376ab

import Theorems.hex_e4.hex_e8.Thm_WildeQIT_ZhangAudenaert_fano_inequality
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.hex_dd.hex_48.Def_WildeQIT_condEntropy
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_1f.hex_8c.Def_WildeQIT_IsMarkovChain
import Definitions.hex_04.hex_4f.Def_WildeQIT_ZhangAudenaert_probNe
/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 10.7.3, p. 305.
-/

namespace WildeQIT.Feedback

/-- **Theorem 10.7.3 (Fano's Inequality).**
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 10.7.3,
(10.79)–(10.80), p. 305 (sharpness construction (10.91), p. 306): if `X → Y → X̂` is a Markov
chain, with `X̂` an estimate of `X`, and `p_e ≡ Pr{X̂ ≠ X}`, then
`H(X|Y) ≤ H(X|X̂) ≤ h₂(p_e) + p_e log(|𝒳| − 1)`; moreover
`lim_{p_e → 0} h₂(p_e) + p_e log(|𝒳| − 1) = 0`, and the bound is sharp: some choice of `X` and
`Y` saturates it.

The statement has three parts:
1. for every finite alphabet `β` of `Y` and every joint distribution `p` of `(X, Y, X̂)` on
   `α × β × α` forming a Markov chain, `H(X|Y) ≤ H(X|X̂) ≤ h₂(p_e) + p_e log(|α| − 1)`;
2. the limit (10.80), with `|α|` fixed, stated as a two-sided limit at `0` (which contains the
   limit through probabilities `p_e ≥ 0`);
3. sharpness: for every `ε ∈ [0, 1]` there is a Markov chain `X → Y → X̂` (with `Y` and `X̂`
   in the alphabet `α`) whose error probability is `ε` and whose `H(X|Y)` equals the bound, so
   both inequalities of (10.79) are equalities. This needs `|α| ≥ 2` unless `ε = 0`.

**Formalization Note.** Random variables are represented by their joint distribution
`p : FinDist (α × β × α)` of `(X, Y, X̂)`; `H(X|Y) = condEntropy p.margXY`,
`H(X|X̂) = condEntropy p.margXZ`, `p_e = WildeQIT.ZhangAudenaert.probNe p.margXZ`. Entropies are in bits. The
logarithm `log(|α| − 1)` is `Real.logb 2 ((Fintype.card α : ℝ) − 1)`, with real subtraction;
at `|α| = 1` it is `Real.logb 2 0 = 0`, and then `p_e = 0`. The same statement is drafted in
missions V and XIII; it is restated here because drafts cannot import drafts. -/
theorem _root_.solution {α : Type} [Fintype α] [DecidableEq α] :
    (∀ (β : Type) [Fintype β] (p : FinDist (α × β × α)), p.IsMarkovChain →
        condEntropy p.margXY ≤ condEntropy p.margXZ ∧
          condEntropy p.margXZ ≤ binaryEntropy (WildeQIT.ZhangAudenaert.probNe p.margXZ) +
            WildeQIT.ZhangAudenaert.probNe p.margXZ * Real.logb 2 ((Fintype.card α : ℝ) - 1)) ∧
      Filter.Tendsto
        (fun pe : ℝ => binaryEntropy pe + pe * Real.logb 2 ((Fintype.card α : ℝ) - 1))
        (nhds 0) (nhds 0) ∧
      (Nonempty α → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (2 ≤ Fintype.card α ∨ ε = 0) →
        ∃ p : FinDist (α × α × α), p.IsMarkovChain ∧ WildeQIT.ZhangAudenaert.probNe p.margXZ = ε ∧
          condEntropy p.margXY = binaryEntropy ε + ε * Real.logb 2 ((Fintype.card α : ℝ) - 1)) := by
  exact _root_.WildeQIT.ZhangAudenaert.fano_inequality (α := α)

end WildeQIT.Feedback

