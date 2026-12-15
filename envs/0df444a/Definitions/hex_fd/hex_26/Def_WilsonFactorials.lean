-- Prove2me | Definitions.hex_fd.hex_26.Def_WilsonFactorials
-- name    : WilsonFactorials
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:28.479048+00:00
-- url     : https://prove2.me/theorems/fd26a6ab-8ad4-5804-a515-11e5a3bc8e31
-- title:
--   Hyperfactorial
-- statement:
--   `hyperFactorial n` is the hyperfactorial $H(n) = \prod_{k=1}^{n} k^k$ (OEIS A002109), with $H(0) = 1$.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, hyperfactorial H(n) (Theorem 5)

import Mathlib.Algebra.BigOperators.Intervals

namespace WilsonFactorials

/-- The hyperfactorial `H(n) = ∏_{k=1}^{n} k^k` (OEIS A002109), with empty product `H(0) = 1`. -/
def hyperFactorial (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ k

end WilsonFactorials


