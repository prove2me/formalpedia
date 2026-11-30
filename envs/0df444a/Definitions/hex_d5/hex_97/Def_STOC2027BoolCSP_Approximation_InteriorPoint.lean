-- Prove2me | Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint
-- name    : STOC2027BoolCSP_Approximation_InteriorPoint
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:43.160031+00:00
-- url     : https://prove2.me/theorems/d597d719-7305-4277-9c9c-9f9bdcf47a6e
-- title:
--   The explicit rational interior point $G_0$ of Lemma 7.1
-- statement:
--   The explicit rational interior point of the common-reference relaxation, from the proof of Lemma 7.1.
--
--   Fix $k$, put $m=k+1$, $t=\frac1{2m}$ and $r=\frac1{4m}$. For a conjunction instance with $n$ variables and $M$ clauses, index the Gram matrix by $e,d_1,\dots,d_n$ (the shared block, of size $N=n+1$) followed by $z_1,\dots,z_M$. For clause $C$ with literals $x_i=\sigma_{C,i}$ ($i\in C$) let
--   $$c_C=t\Bigl(e+\sum_{i\in C}\sigma_{C,i}\,d_i\Bigr)\in\mathbb Q^{N}$$
--   be $t$ times its signed incidence vector, and let $C_0$ be the $N\times M$ matrix with columns $c_C$. Then
--   $$G_0=\begin{pmatrix} I_N & C_0\\ C_0^{\mathsf T} & C_0^{\mathsf T}C_0+rI_M\end{pmatrix}.$$
--   It is the Gram matrix of orthonormal $e,d_1,\dots,d_n$ together with $z_C=t(e+\sum_{i\in C}\sigma_{C,i}d_i)+\sqrt r\,f_C$ for private orthonormal $f_C$, yet all its entries are rational.
--
--   $G_0$ is the quantitative interior point of Lemma 7.1, which supplies the inner and outer radii required by the ellipsoid method for (32).
--
--   **Formalization Note** `ipCol C c` is the column $c_C$ (coordinate $0$ is $e$, coordinate $i+1$ is $d_i$), `sgnQ` the rational sign of a sign bit, and `G0mat C` the matrix above.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.1, proof of Lemma 7.1, printed p. 13

import Mathlib
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP

namespace STOC2027BoolCSP.Approximation

/-- The rational sign `σ ∈ {-1, 1}` of a sign bit (`true ↦ 1`). -/
def sgnQ (b : Bool) : ℚ := if b then 1 else -1

/-- The shared-block column of clause `c` in the proof of Lemma 7.1 (printed p. 13): `t` times the
signed incidence vector `e + Σ_{i ∈ C} σ_{C,i} d_i`, with `t = 1/(2m)`, `m = k + 1`. Coordinate `0`
is `e`, coordinate `i + 1` is `d_i`. -/
def ipCol {k : ℕ} (C : ConjInstance k) (c : Fin C.M) (a : Fin (C.n + 1)) : ℚ :=
  (1 / (2 * ((k : ℚ) + 1))) *
    (if a = 0 then 1 else
      ∑ j : Fin k, if ((C.clause c).vars j).succ = a then sgnQ ((C.clause c).sign j) else 0)

/-- The explicit rational interior point `G₀` of Lemma 7.1 (printed p. 13): the Gram matrix of the
orthonormal shared vectors `e, d_1, …, d_n` and of `z_C = t(e + Σ_{i∈C} σ_{C,i} d_i) + √r f_C`
(`f_C` private orthonormal vectors, `t = 1/(2m)`, `r = 1/(4m)`), i.e.
`G₀ = [[I_N, C₀], [C₀ᵀ, C₀ᵀC₀ + r I_M]]`. -/
def G0mat {k : ℕ} (C : ConjInstance k) : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ
  | Sum.inl a, Sum.inl b => if a = b then 1 else 0
  | Sum.inl a, Sum.inr c => ipCol C c a
  | Sum.inr c, Sum.inl a => ipCol C c a
  | Sum.inr c, Sum.inr c' =>
      (∑ a, ipCol C c a * ipCol C c' a) + if c = c' then 1 / (4 * ((k : ℚ) + 1)) else 0

end STOC2027BoolCSP.Approximation


