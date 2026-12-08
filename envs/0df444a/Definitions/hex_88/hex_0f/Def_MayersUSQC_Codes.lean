-- Prove2me | Definitions.hex_88.hex_0f.Def_MayersUSQC_Codes
-- name    : MayersUSQC_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:23.348489+00:00
-- url     : https://prove2.me/theorems/880ff769-671a-5531-9fe2-c616cab27cfb
-- title:
--   Hamming weight and distance, the set $G^*$ and minimal weight $d_W$, binary entropy in bits and its inverse
-- statement:
--   For binary strings indexed by a finite set: the **Hamming weight** (number of $1$s) and the **Hamming distance** $d(\alpha,\beta)$. For an $r\times n$ parity check matrix $F$ and an $m\times n$ privacy matrix $K$ over $GF(2)$:
--
--   * $G^*$ is the set of linear combinations of rows of $F$ and $K$ "which contain at least one row in $K$" (p. 360), i.e. the strings $uF+wK$ with $w\ne0$; the paper writes it $C^\perp[F,K]-C^\perp[F]$;
--   * $d_W$ is the minimal weight of the strings of $G^*$ ($+\infty$ when $G^*$ is empty, i.e. $m=0$); `dWGt F K t` means $d_W>t$ and `dWGe F K t` means $d_W\ge t$.
--
--   $H(x)=-x\log_2x-(1-x)\log_2(1-x)$ is the binary entropy in bits (p. 370) and $H^{-1}$ its inverse on $[0,1/2]$, a bijection $[0,1]\to[0,1/2]$.
--
--   **Formalization Note** $G^*$ is read as the set of combinations with a nonzero coefficient on the rows of $K$. It equals $C^\perp[F,K]-C^\perp[F]$ when the rows of $K$ are linearly independent modulo those of $F$; otherwise it also contains strings of $C^\perp[F]$, including $0$, so that $d_W=0$. This is the reading under which the paper's remark "$d_W>0$ implies that the rows of $K$ are linearly independent" (p. 360) holds, and it is the event bounded in the proof of Lemma 4 (p. 360: some string of $C^\perp[F]\oplus C^\perp[K]^*$ in the sphere $\mathbf S$ around $\mathbf0$). `H2inv` is `Function.invFunOn H2 [0, 1/2]`; every statement applies it only to arguments in $[0,1]$.
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Section 3.2, p. 360; Section 4.2, p. 370

import Mathlib

/-!
# Linear codes over GF(2), the minimal weight `d_W`, binary entropy and its inverse

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 3.2 (p. 360), Section 4.2 (p. 370) and Appendix C.

Strings indexed by a finite set `ι` of positions are vectors `ι → ZMod 2`; `F • g` is
`F.mulVec g` over `ZMod 2`.
-/

namespace MayersUSQC

variable {ι : Type*} [Fintype ι]

/-- The Hamming weight of a binary string: the number of positions holding `1`. -/
def hammingWt (x : ι → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- The Hamming distance `d(α, β)`: the number of positions where `α` and `β` differ. -/
def hamDist (x y : ι → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

/-- `G*` (p. 360): "the set of linear combinations of rows in `F` and `K` which contains at the
least one row in `K`", i.e. the strings `u • F + w • K` (sums over `GF(2)`) whose coefficient
vector `w` on the rows of `K` is nonzero. The paper writes this set as `C^⊥[F, K] − C^⊥[F]`; the
two agree when the rows of `K` are linearly independent modulo the rows of `F`, and otherwise
`G*` contains the zero string (p. 360: "`d_W > 0` implies that the rows of `K` are linearly
independent"). -/
def kCombos {r m : ℕ} (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2)) :
    Set (ι → ZMod 2) :=
  {x | ∃ (u : Fin r → ZMod 2) (w : Fin m → ZMod 2), w ≠ 0 ∧ x = Matrix.vecMul u F + Matrix.vecMul w K}

/-- `d_W` (p. 360): the minimal weight of the strings in `G*`, in `ℕ∞`; it is `⊤ = +∞` when `G*`
is empty (exactly when `m = 0`). -/
noncomputable def dW {r m : ℕ} (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2)) :
    ℕ∞ :=
  ⨅ x ∈ kCombos F K, (hammingWt x : ℕ∞)

/-- `d_W > t` for a real `t`: every string of `G*` has weight greater than `t` (true when `G*` is
empty, `d_W = +∞`). -/
def dWGt {r m : ℕ} (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2)) (t : ℝ) :
    Prop :=
  ∀ x ∈ kCombos F K, t < (hammingWt x : ℝ)

/-- `d_W ≥ t` for a real `t`: every string of `G*` has weight at least `t`. -/
def dWGe {r m : ℕ} (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2)) (t : ℝ) :
    Prop :=
  ∀ x ∈ kCombos F K, t ≤ (hammingWt x : ℝ)

/-- The binary entropy in bits (p. 370), `H(x) = −[x log₂ x + (1 − x) log₂(1 − x)]`, with
`0 log 0 = 0`. Mathlib's `Real.binEntropy` is in nats. -/
noncomputable def H2 (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

/-- `H^{−1}` (pp. 360, 370): the inverse of the binary entropy `H` restricted to `[0, 1/2]`,
a bijection `[0, 1/2] → [0, 1]`. Only arguments in `[0, 1]` are meaningful; every statement that
uses `H2inv` assumes its argument lies there. -/
noncomputable def H2inv (y : ℝ) : ℝ := Function.invFunOn H2 (Set.Icc (0 : ℝ) (1 / 2)) y

end MayersUSQC


