-- Prove2me | Definitions.hex_05.hex_da.Def_QFTLocalOps_Problem
-- name    : QFTLocalOps_Problem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:38.606491+00:00
-- url     : https://prove2.me/theorems/05dac2ae-8025-5167-ab12-79aaa574e598
-- title:
--   Instances of Problem II
-- statement:
--   An instance of Problem II is a Bell scenario $(M,N)$ and a behavior $P\in C_{ns}$ with rational entries, encoded as $(M,N,\ell)\in\mathbb N\times\mathbb N\times\mathrm{List}\,\mathbb Q$ with $\ell$ listing $P(a,b|\alpha,\beta)$ in lexicographic order; the encoding is `Primcodable`, so computability of decision procedures is Mathlib's `Computable`.
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 35, Section V C 4 (Problem II)

import Mathlib
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell

namespace QFTLocalOps

/-! # Instances of Problem II (arXiv:2607.12976v2, Section V C 4, p. 35)

An instance is a bipartite Bell scenario `(M, N)` and a behavior `P` with rational entries, encoded
as a triple `(M, N, l) ∈ ℕ × ℕ × List ℚ` (a `Primcodable` type), where `l` lists the values
`P(a,b|α,β)` in lexicographic order of `(a, b, α, β)`. -/

/-- The behavior encoded by the list `l`: `P(a,b|α,β) = l[((a M + b) N + α) N + β]`. -/
noncomputable def decodeBehavior (M N : ℕ) (l : List ℚ) : Behavior M N :=
  fun a b α β => ((l.getD (((a.val * M + b.val) * N + α.val) * N + β.val) 0 : ℚ) : ℝ)

/-- A valid instance of Problem II: the list has exactly `M² N²` entries and the encoded behavior
is non-signalling. -/
def IsProblemIIInstance (x : ℕ × ℕ × List ℚ) : Prop :=
  x.2.2.length = x.1 ^ 2 * x.2.1 ^ 2 ∧ decodeBehavior x.1 x.2.1 x.2.2 ∈ Cns x.1 x.2.1

end QFTLocalOps


