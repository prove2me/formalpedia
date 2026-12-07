-- Prove2me | Definitions.hex_00.hex_07.Def_WalkingCat_Codes
-- name    : WalkingCat_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:45.387959+00:00
-- url     : https://prove2.me/theorems/000725a0-08c8-585b-bd80-73de59e0b010
-- title:
--   Minimum distance of a GB/BB code, $[[n,k,d]]$ parameters, and the codes Q102, Q70, Q54
-- statement:
--   For $\ell,m\ge1$ let $S_\ell$ be the $\ell\times\ell$ cyclic shift, $x=S_\ell\otimes I_m$, $y=I_\ell\otimes S_m$, and let $A,B$ be sums of monomials $x^iy^j$ over $\mathbb F_2$. The **bivariate bicycle** (BB) code of $(A,B)$ is the CSS code on $n=2\ell m$ qubits with check matrices
--   $$H_X=[A\mid B],\qquad H_Z=[B^{\mathsf T}\mid A^{\mathsf T}];$$
--   **generalized bicycle** (GB) codes are the case $m=1$. A vector $v\in\mathbb F_2^n$ is a **nontrivial logical operator** if $X^v$ commutes with all $Z$-checks ($H_Zv=0$) and is not an $X$-stabilizer ($v\notin\mathrm{row}(H_X)$), or $Z^v$ commutes with all $X$-checks ($H_Xv=0$) and is not a $Z$-stabilizer ($v\notin\mathrm{row}(H_Z)$).
--
--   1. The code has **minimum distance exactly $d$** if some nontrivial logical operator has Hamming weight $d$ and every nontrivial logical operator has weight at least $d$.
--   2. The code is an $[[n,k,d]]$ code if $n=2\ell m$, $k=n-\operatorname{rank}H_X-\operatorname{rank}H_Z$, and its minimum distance is exactly $d$.
--   3. The codes of the paper (Table XXX, p. 104):
--      - **Q102** (GB, $\ell=51$, $m=1$): $A=x^{22}+x^{26}+x^{37}+x^{50}$, $B=x^{19}+x^{28}+x^{29}+x^{35}$;
--      - **Q70** (BB, $\ell=7$, $m=5$): $A=y^{2}+x^{2}+x^{3}+x^{4}$, $B=y+x+x^{3}$;
--      - **Q54** (GB, $\ell=27$, $m=1$): $A=x^{8}+x^{13}+x^{15}+x^{16}$, $B=x^{7}+x^{8}+x^{10}+x^{15}$.
--
--   For CSS codes the paper's minimum distance (the least weight of a Pauli operator commuting with all stabilizers and not itself a stabilizer, App. B) equals $\min(d_X,d_Z)$, which is the quantity defined here.
--
--   **Formalization Note** Check matrices, logical operators, weights and $k$ come from the published `BBCode_Setting` definitions; a polynomial is its support in $\mathbb Z_\ell\times\mathbb Z_m$, the monomial $x^iy^j$ being $(i,j)$, and its circulant has a $1$ in row $g$, column $g+t$ for every monomial $t$, i.e. $x=S_\ell\otimes I_m$. The dimension is stated additively, $\operatorname{rank}H_X+\operatorname{rank}H_Z+k=n$.
-- source:
--   arXiv:2604.19481v1, App. B pp. 101-102 (code parameters); Table XXX and caption p. 104 (GB/BB codes, Q102, Q70, Q54)

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting

/-!
Minimum distance and parameters of a GB/BB code, and the codes Q102, Q70 and Q54 of
Tripier et al., arXiv:2604.19481v1 (Table XXX p. 104; App. B pp. 101-102; Introduction p. 5).
The check matrices `H_X = [A | B]`, `H_Z = [Bᵀ | Aᵀ]`, logical operators and weights are the
published `BBCode_Setting` ones; the monomial `x^i y^j` is the element `(i, j)` of
`ZMod ℓ × ZMod m`, with `x = S_ℓ ⊗ I_m` and `y = I_ℓ ⊗ S_m`.
-/

namespace WalkingCat

open BBCode

/-- `v` is a nontrivial logical operator of the CSS code of `(A, B)`: the X-type Pauli `X^v`
or the Z-type Pauli `Z^v` commutes with every stabilizer generator and is not a stabilizer. -/
def IsNontrivialLogical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) : Prop :=
  IsXLogical A B v ∨ IsZLogical A B v

/-- The minimum distance of the code of `(A, B)` is exactly `d`: some nontrivial logical
operator has weight `d`, and every nontrivial logical operator has weight at least `d`
(that is, `d = min(d_X, d_Z)`). -/
def HasMinDistance {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m) (d : ℕ) : Prop :=
  (∃ v, IsNontrivialLogical A B v ∧ weight v = d) ∧
    ∀ v, IsNontrivialLogical A B v → d ≤ weight v

/-- The code of `(A, B)` is an `[[n, k, d]]` code: `n = 2ℓm` physical qubits,
`k = n - rank H_X - rank H_Z` logical qubits and minimum distance exactly `d`. -/
def HasParameters {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m) (n k d : ℕ) : Prop :=
  n = 2 * (l * m) ∧ NumLogical A B k ∧ HasMinDistance A B d

/-- Q102 (GB, `ℓ = 51`, `m = 1`): `A = x^22 + x^26 + x^37 + x^50`. -/
def q102A : Poly 51 1 := {(22, 0), (26, 0), (37, 0), (50, 0)}

/-- Q102: `B = x^19 + x^28 + x^29 + x^35`. -/
def q102B : Poly 51 1 := {(19, 0), (28, 0), (29, 0), (35, 0)}

/-- Q70 (BB, `ℓ = 7`, `m = 5`): `A = y^2 + x^2 + x^3 + x^4`. -/
def q70A : Poly 7 5 := {(0, 2), (2, 0), (3, 0), (4, 0)}

/-- Q70: `B = y + x + x^3`. -/
def q70B : Poly 7 5 := {(0, 1), (1, 0), (3, 0)}

/-- Q54 (GB, `ℓ = 27`, `m = 1`): `A = x^8 + x^13 + x^15 + x^16`. -/
def q54A : Poly 27 1 := {(8, 0), (13, 0), (15, 0), (16, 0)}

/-- Q54: `B = x^7 + x^8 + x^10 + x^15`. -/
def q54B : Poly 27 1 := {(7, 0), (8, 0), (10, 0), (15, 0)}

end WalkingCat


