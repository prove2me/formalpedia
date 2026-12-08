-- Prove2me | Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
-- name    : ExplicitSuperadd_Adders
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:54.901471+00:00
-- url     : https://prove2.me/theorems/37d555c3-aa1d-5808-a45a-37264dbfaf2b
-- title:
--   Quantum adders $\mathrm{ADD}_{B\to A}$, $\mathrm{ADD}_{A\to B}$, $T_i$, the tensor family $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$, words $T^{\varepsilon}_{w}$, $B_L$ and $\Delta_r$
-- statement:
--   On $\mathbb C^Q_A\otimes\mathbb C^Q_B$ with computational basis $|a\rangle_A|b\rangle_B$, $a,b\in\mathbb Z/Q$ (all arithmetic mod $Q$):
--
--   - $\mathrm{ADD}_{B\to A}|a\rangle|b\rangle=|a+2b\rangle|b\rangle$, $\mathrm{ADD}_{A\to B}|a\rangle|b\rangle=|a\rangle|b+2a\rangle$ (Eqs. (16)-(17), (52)-(53)), permutation unitaries, and $\mathrm{ADD}_{B\to A}^{-1}|a\rangle|b\rangle=|a-2b\rangle|b\rangle$.
--   - $T_i=\mathrm{ADD}_{B\to A}^i\,\mathrm{ADD}_{A\to B}\,\mathrm{ADD}_{B\to A}^{-i}$ for $i\in[M]=\{0,\dots,M-1\}$ (Supplement p. 7); the Letter's $U_I$ of Eq. (18), $1\le I\le k$, is $T_{I-1}$ with $M=k$.
--   - For unitaries $T_1,\dots,T_M\in M_d$ and $I=(i_1,\dots,i_r)$: $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$ on $(\mathbb C^d)^{\otimes r}$; the tensor adder family is this with the $T_i$ above ($k=M^r$, $n=Q^{2r}$).
--   - Words: $T^{\varepsilon}_{w}=T_{w_1}^{\varepsilon_1}\cdots T_{w_m}^{\varepsilon_m}$ for $w\in[M]^m$, $\varepsilon\in\{-1,+1\}^m$ (Eq. (55)).
--   - $B_L=(4M-1)^{4L}+1$ and $\Delta_r=\sqrt{(M+9)^r-M^r}$.
--
--   **Formalization Note** $\{-1,+1\}$ is the unit group $\mathbb Z^\times$ and $T^{-1}$ the matrix inverse. The tensor product $U_I$ is the matrix on $(\mathbb C^d)^{\otimes r}$, indexed by $r$-tuples, with entries $\prod_tT_{i_t}(a_t,b_t)$.
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Eqs. (16)-(18), p. 4 (PDF 4); Supplement Eqs. (52)-(53), (55), pp. 7-9 (PDF 12-14)

import Mathlib

/-!
# Quantum adders, the unitaries `T_i`, `U_I`, words `T^ε_w`, `B_L` and `Δ_r`

H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2: Eqs. (16)-(18) (p. 4); Supplement
Eqs. (52)-(53), (55), Proposition 3 and Lemma 6 (pp. 7-9).

Registers `ℂ^Q_A ⊗ ℂ^Q_B` are indexed by `ZMod Q × ZMod Q` (computational basis `|a⟩_A|b⟩_B`,
all arithmetic mod `Q`).
-/

noncomputable section

namespace ExplicitSuperadd

open Matrix

/-- `ADD_{B→A} |a⟩|b⟩ = |a + 2b⟩|b⟩` (Eqs. (16), (52)), as a permutation matrix. -/
def addBA (Q : ℕ) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = (y.1 + 2 * y.2, y.2) then 1 else 0

/-- `ADD_{A→B} |a⟩|b⟩ = |a⟩|b + 2a⟩` (Eqs. (17), (53)). -/
def addAB (Q : ℕ) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = (y.1, y.2 + 2 * y.1) then 1 else 0

/-- `ADD_{B→A}^{-1} |a⟩|b⟩ = |a − 2b⟩|b⟩`. -/
def addBAInv (Q : ℕ) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = (y.1 - 2 * y.2, y.2) then 1 else 0

/-- `T_i = ADD_{B→A}^i ADD_{A→B} ADD_{B→A}^{-i}` for `i ∈ [M] = {0, …, M−1}` (Supplement p. 7;
the Letter's `U_I` of Eq. (18) is `T_{I−1}` with `M = k`). -/
def Tadd (Q M : ℕ) [NeZero Q] (i : Fin M) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  addBA Q ^ (i : ℕ) * addAB Q * addBAInv Q ^ (i : ℕ)

/-- `U_I = T_{i₁} ⊗ ⋯ ⊗ T_{i_r}` for `I = (i₁, …, i_r)`, acting on `(ℂ^d)^{⊗r}` indexed by
`Fin r → d`: `(U_I)_{a,b} = ∏_t (T_{i_t})_{a_t, b_t}`. -/
def tensorFam {d : Type*} {M r : ℕ} (T : Fin M → Matrix d d ℂ) (I : Fin r → Fin M) :
    Matrix (Fin r → d) (Fin r → d) ℂ :=
  fun a b => ∏ t, T (I t) (a t) (b t)

/-- The tensor adder family `U_I = T_{i₁} ⊗ ⋯ ⊗ T_{i_r}`, `I ∈ [M]^r`, on
`(ℂ^Q ⊗ ℂ^Q)^{⊗r}` (Supplement p. 7): `k = M^r` unitaries of size `n = Q^{2r}`. -/
def Uadd (Q M r : ℕ) [NeZero Q] (I : Fin r → Fin M) :
    Matrix (Fin r → ZMod Q × ZMod Q) (Fin r → ZMod Q × ZMod Q) ℂ :=
  tensorFam (Tadd Q M) I

/-- The word `T^ε_w = T_{w₁}^{ε₁} T_{w₂}^{ε₂} ⋯ T_{w_m}^{ε_m}` (Eq. (55)), `ε_j ∈ {−1, +1} = ℤˣ`
(`T^{-1}` is the matrix inverse). -/
def wordProd {Q M : ℕ} [NeZero Q] {m : ℕ} (w : Fin m → Fin M) (ε : Fin m → ℤˣ) :
    Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  (List.ofFn fun j => Tadd Q M (w j) ^ ((ε j : ℤ))).prod

/-- `B_L = (4M − 1)^{4L} + 1` (Proposition 3, Lemma 5). -/
def BL (M L : ℕ) : ℕ := (4 * M - 1) ^ (4 * L) + 1

/-- `Δ_r = √((M + 9)^r − M^r)` (Proposition 3, Lemma 6). -/
def DeltaR (M r : ℕ) : ℝ := Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)

end ExplicitSuperadd


