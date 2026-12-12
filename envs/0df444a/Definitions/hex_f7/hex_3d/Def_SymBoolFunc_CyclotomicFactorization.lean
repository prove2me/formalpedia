-- Prove2me | Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
-- name    : SymBoolFunc_CyclotomicFactorization
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:27:41.940435+00:00
-- url     : https://prove2.me/theorems/f73d7f03-a1dc-529c-aa0a-665cf2ca77f0
-- title:
--   Products of cyclotomic polynomials $\prod_q\Phi_q$ (with multiplicity)
-- statement:
--   - **`IsCyclotomicProduct P`**: an integer polynomial $P\in\mathbb Z[z]$ is a finite product of cyclotomic polynomials of positive order, with repetitions allowed:
--   $$P=\prod_{q\in s}\Phi_q(z)\qquad\text{for some finite multiset }s\text{ of positive integers.}$$
--
--   This is the conclusion of Corollary 5.6 (*Long agreement is cyclotomic*, Section 5.3). If $y$ agrees with signs on a block of length $N\ge C_Vd\log(2d)(\log6d)^3$, then $P$ is a product of cyclotomic polynomials, so $P\in\mathbb Z[z]$ and all its roots are roots of unity. In Section 10.2 (long agreement) this gives $T=0$, a trivial filter and, with the empty arc near $-1$, a bounded period.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.3, Corollary 5.6; used in Section 10.2 (Long agreement). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CyclotomicFactorization.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts

namespace SymBoolFunc

open Polynomial

/-- A finite product of positive-order cyclotomic polynomials, with multiplicities. -/
def IsCyclotomicProduct (P : ℤ[X]) : Prop :=
  ∃ s : Multiset ℕ, (∀ q ∈ s, 0 < q) ∧ P = (s.map (fun q ↦ cyclotomic q ℤ)).prod

end SymBoolFunc


