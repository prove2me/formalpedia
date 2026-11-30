-- Prove2me | Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode
-- name    : IPPComplexities_Unconditional_DiagCode
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:46.320989+00:00
-- url     : https://prove2.me/theorems/21fcc8d9-61ef-5b58-a212-37849d0fe31d
-- title:
--   Code trees and table provers
-- statement:
--   Code trees and table provers used in the lower-bound argument.
--
--   A *code tree* at length $n$ assigns to each of the $D=2^{\lfloor n/16\rfloor+1}$ heap slots a label of $n+3$ bits; `runCT` runs it exactly like a single tree of a code in the diagonal property (labels outside the slots read as $0$, i.e. reject). The *heap index* of a transcript $t\in\{0,1\}^*$ is $1$ for the empty transcript and $2\tau+b$ after appending $b$ to a transcript of index $\tau$. The *table prover* with table $P\in\mathbb N$ answers, after transcript $t$, the deterministic bit $P_{\mathrm{heapIdx}(t)}$ (bit of $P$ at that position).
--
--   Every resource-bounded verifier of depth at most $\lfloor n/16\rfloor$ induces a probability law on code trees, and table provers suffice to estimate its acceptance probabilities; these objects make that reduction precise.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (printed pp. 8–9) and Lemma 3.1 (p. 7)

import Definitions.hex_d1.hex_07.Def_IPPComplexities_Unconditional_DiagAlg

namespace IPPComplexities.Unconditional.Diag

/-- A code tree at length `n`: one label per heap slot. -/
abbrev CT (n : ℕ) := Fin (slots n) → Fin (2 ^ width n)

/-- Run of a code tree (labels outside the slots read as `0`, i.e. reject). -/
def runCT (n : ℕ) (T : CT n) (x P : ℕ) : Bool :=
  runWith (fun pos => if h : pos < slots n then (T ⟨pos, h⟩ : ℕ) else 0) x P (dep n + 1) 1 1

/-- Heap index of a transcript: the empty transcript has index `1`, and appending `b`
maps `τ` to `2τ + b`. -/
def heapIdx (t : List Bool) : ℕ := t.foldl (fun τ b => 2 * τ + if b then 1 else 0) 1

/-- The deterministic prover reading its bits from the table `P` at the transcript's heap index. -/
noncomputable def pureProver (P : ℕ) : Prover := fun t => PMF.pure (decide (bit P (heapIdx t) = 1))

end IPPComplexities.Unconditional.Diag


