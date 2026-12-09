-- Prove2me | Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
-- name    : SelfTestG5_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:04.625544+00:00
-- url     : https://prove2.me/theorems/fa471be5-8791-50a0-bfe5-fe31d3c45db9
-- title:
--   The fixed extraction circuit $V_A$, $V_B$ (B.3)–(B.10), the coordinate changes (B.29)–(B.31), $P_i$ (C.1), the loss (B.1) and $h_{\mathrm{loss}}$ (D.2)
-- statement:
--   For measurement operators $A_{xa}$, $B_{yb}$ (in any complex $*$-algebra): $Q_i=B_{0i}$; $U=A_{00}+A_{01}$, $W=A_{02}+A_{03}$, $V=A_{11}+A_{12}$, $T=A_{13}+A_{14}$ (B.3); $(K_0,\dots,K_4)=(VU,TU,VW,TW,A_{04})$, $(L_0,L_1)=(A_{10}U,A_{10}W)$ (B.4); $f=2(A_{01}+A_{02})-I$, $F=2(B_{10}+B_{11})-I$, $g=2(A_{10}+A_{12}+A_{13})-I$, $G=2(B_{10}+B_{12}+B_{13})-I$ (B.6); $(T^A_0,\dots,T^A_3)=(I,f,g,-fg)$, $(T^B_0,\dots,T^B_3)=(I,F,G,-FG)$ (B.7). For $v=(s_0,s_1,s_2,s_3)/2\in\{h,k\}$: $E(L)=(I+iL)/\sqrt2$, $D_v=s_0Q_0-is_1Q_1-is_2Q_2+s_3Q_3+Q_4$, $V_v=[D_vE(F)E(G)]^\dagger$ (B.8); $T^A_4=I-2A_{22}$, $T^B_4=-V_h(I-2B_{12})V_h^\dagger$ (B.9); and
--
--   $$V_A\zeta=\sum_{i=0}^4|i\rangle\otimes T^A_iK_i\zeta\otimes|g\rangle+\sum_{j=0}^1|0\rangle\otimes L_j\zeta\otimes|b_j\rangle,\qquad V_B\zeta=\sum_{i=0}^4|i\rangle\otimes T^B_iQ_i\zeta\quad\text{(B.10)}.$$
--
--   For $x=2,3$ and $y=1,2$: $U_2=I$, $U_3=g$, $r_2=0$, $r_3=2$, $V_1=V_h$, $V_2=V_k$ (B.29), $C_y=B_{y2}+B_{y3}$ (B.30), and $s_{21}=-1$, $s_{31}=-1$, $s_{22}=+1$, $s_{32}=-1$ (B.31). Alice's pair projections are $P_0=UV$, $P_1=UT$, $P_2=WV$, $P_3=WT$, $P_4=A_{04}$ (C.1). For $i\in\{0,1,2,3\}$, $i\oplus1$ and $i\oplus2$ change the last and first binary digit, $i\oplus3=(i\oplus1)\oplus2$.
--
--   A projective measurement family has Hermitian idempotent effects summing to $I$ at each question. The loss of a vector $\Omega\in H_A\otimes H_B\otimes H_E$ is $\sum_{w(x,y,a,b)=0}\|A_{xa}B_{yb}\Omega\|^2$ (left side of (B.1)), and $h_{\mathrm{loss}}=\frac1{12}\sum_{w(x,y,a,b)=0}a_{xa}b_{yb}$ (D.2). For operators $a_{xa}$, $b_{yb}$ on one Hilbert space, the joint column $V$ has coefficients $c_A(i,f)c_B(j)$, the product of the coefficients of $V_A$ and $V_B$.
--
--   **Formalization Note** The circuit is written once for any ring with star and a $\mathbb C$-algebra structure, so it applies to matrices and to bounded operators on a Hilbert space. The flag register is $\{0,1,2\}$ with $0=g$, $1=b_0$, $2=b_1$. $V_A$, $V_B$ are matrices $H_A\to\mathbb C^5\otimes H_A\otimes\mathbb C^3$ and $H_B\to\mathbb C^5\otimes H_B$. The families indexed by $x$, $y$ in (B.29)–(B.31) are only used at $x\in\{2,3\}$, $y\in\{1,2\}$.
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Appendix B.1, Eqs. (B.1), (B.3)–(B.10), pp. 15–16; Appendix B.5, Eqs. (B.29)–(B.31), p. 21; Eq. (C.1), p. 24; Eq. (D.2), p. 29

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction

/-!
# The fixed extraction circuit and the projective setting of Appendices B and D

R. Chen, arXiv:2609.24349v1, Appendix B.1, Eqs. (B.1), (B.3)–(B.10) (pp. 15–16); Appendix B.5,
Eqs. (B.29)–(B.31) (p. 21); Appendix C.1, Eq. (C.1) (p. 24); Appendix D.2, Eq. (D.2) (p. 29).

The circuit is written once, generically, for measurement operators `A x a`, `B y b` in any
complex `*`-algebra `R` (matrices for Appendix B and Lemma D.1, bounded operators on a Hilbert space
for Lemma D.2):

* `Q_i = B_{0i}`; `U = A00 + A01`, `W = A02 + A03`, `V = A11 + A12`, `T = A13 + A14` (B.3);
* `(K0, …, K4) = (VU, TU, VW, TW, A04)`, `(L0, L1) = (A10 U, A10 W)` (B.4) (the right factor acts
  first);
* `f = 2(A01 + A02) − I`, `F = 2(B10 + B11) − I`, `g = 2(A10 + A12 + A13) − I`,
  `G = 2(B10 + B12 + B13) − I` (B.6);
* `(T^A_0, …, T^A_3) = (I, f, g, −fg)`, `(T^B_0, …, T^B_3) = (I, F, G, −FG)` (B.7);
* for `v = (s0, s1, s2, s3)/2 ∈ {h, k}`: `E(L) = (I + iL)/√2`,
  `D_v = s0 Q0 − i s1 Q1 − i s2 Q2 + s3 Q3 + Q4`, `V_v = [D_v E(F) E(G)]†` (B.8);
* `T^A_4 = I − 2A22`, `T^B_4 = −V_h (I − 2B12) V_h†` (B.9);
* `V_A ζ = Σ_i |i⟩ ⊗ T^A_i K_i ζ ⊗ |g⟩ + Σ_j |0⟩ ⊗ L_j ζ ⊗ |b_j⟩`, `V_B ζ = Σ_i |i⟩ ⊗ T^B_i Q_i ζ`
  (B.10). The flag register is `Fin 3` with `0 = g`, `1 = b0`, `2 = b1`. `coeffA i f` and
  `coeffB j` are the coefficients of `V_A`, `V_B`; `VAmat`, `VBmat` the matrices
  `H_A → ℂ⁵ ⊗ H_A ⊗ ℂ³`, `H_B → ℂ⁵ ⊗ H_B`.
* `U_2 = I`, `U_3 = g`, `r_2 = 0`, `r_3 = 2`, `V_1 = V_h`, `V_2 = V_k` (B.29),
  `C_y = B_{y2} + B_{y3}` (B.30), `s21 = −1`, `s31 = −1`, `s22 = +1`, `s32 = −1` (B.31)
  (the indexed families are only used at `x ∈ {2, 3}`, `y ∈ {1, 2}`).
* `P0 = UV`, `P1 = UT`, `P2 = WV`, `P3 = WT`, `P4 = A04` (C.1).
* `h_loss = (1/12) Σ_{w(x,y,a,b)=0} a_xa b_yb` (D.2); the loss `Σ_{w=0} ‖A_xa B_yb Ω‖²` of (B.1).
-/

open Matrix
open scoped Kronecker

namespace SelfTestG5

noncomputable section

section Circuit

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]

/-- Bob's label projections `Q_i = B_{0i}`. -/
def labelQ (B : Fin 3 → Fin 5 → R) (i : Fin 5) : R := B 0 i

/-- `U = A00 + A01` (B.3). -/
def opU (A : Fin 4 → Fin 5 → R) : R := A 0 0 + A 0 1
/-- `W = A02 + A03` (B.3). -/
def opW (A : Fin 4 → Fin 5 → R) : R := A 0 2 + A 0 3
/-- `V = A11 + A12` (B.3). -/
def opV (A : Fin 4 → Fin 5 → R) : R := A 1 1 + A 1 2
/-- `T = A13 + A14` (B.3). -/
def opT (A : Fin 4 → Fin 5 → R) : R := A 1 3 + A 1 4

/-- Alice's five intended branches `(K0, …, K4) = (VU, TU, VW, TW, A04)` (B.4). -/
def labelK (A : Fin 4 → Fin 5 → R) : Fin 5 → R :=
  ![opV A * opU A, opT A * opU A, opV A * opW A, opT A * opW A, A 0 4]

/-- Alice's two additional branches `(L0, L1) = (A10 U, A10 W)` (B.4). -/
def labelL (A : Fin 4 → Fin 5 → R) : Fin 2 → R := ![A 1 0 * opU A, A 1 0 * opW A]

/-- `f = 2(A01 + A02) − I` (B.6). -/
def reflf (A : Fin 4 → Fin 5 → R) : R := 2 * (A 0 1 + A 0 2) - 1
/-- `g = 2(A10 + A12 + A13) − I` (B.6). -/
def reflg (A : Fin 4 → Fin 5 → R) : R := 2 * (A 1 0 + A 1 2 + A 1 3) - 1
/-- `F = 2(B10 + B11) − I` (B.6). -/
def reflF (B : Fin 3 → Fin 5 → R) : R := 2 * (B 1 0 + B 1 1) - 1
/-- `G = 2(B10 + B12 + B13) − I` (B.6). -/
def reflG (B : Fin 3 → Fin 5 → R) : R := 2 * (B 1 0 + B 1 2 + B 1 3) - 1

/-- `E(L) = (I + iL)/√2` (B.8). -/
def halfTurn (L : R) : R := ((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • L)

/-- `D_v = s0 Q0 − i s1 Q1 − i s2 Q2 + s3 Q3 + Q4` for `v = (s0, s1, s2, s3)/2` (B.8), written
with `s_i = 2 v_i`. -/
def phaseD (B : Fin 3 → Fin 5 → R) (w : Fin 4 → ℝ) : R :=
  ((2 * w 0 : ℝ) : ℂ) • B 0 0 - (Complex.I * ((2 * w 1 : ℝ) : ℂ)) • B 0 1
    - (Complex.I * ((2 * w 2 : ℝ) : ℂ)) • B 0 2 + ((2 * w 3 : ℝ) : ℂ) • B 0 3 + B 0 4

/-- The coordinate change `V_v = [D_v E(F) E(G)]†` (B.8). -/
def chart (B : Fin 3 → Fin 5 → R) (w : Fin 4 → ℝ) : R :=
  star (phaseD B w * halfTurn (reflF B) * halfTurn (reflG B))

/-- Alice's controlled unitaries `(T^A_0, …, T^A_4) = (I, f, g, −fg, I − 2A22)` (B.7), (B.9). -/
def transA (A : Fin 4 → Fin 5 → R) : Fin 5 → R :=
  ![1, reflf A, reflg A, -(reflf A * reflg A), 1 - 2 * A 2 2]

/-- Bob's controlled unitaries `(T^B_0, …, T^B_4) = (I, F, G, −FG, −V_h(I − 2B12)V_h†)`
(B.7), (B.9). -/
def transB (B : Fin 3 → Fin 5 → R) : Fin 5 → R :=
  ![1, reflF B, reflG B, -(reflF B * reflG B),
    -(chart B hv * (1 - 2 * B 1 2) * star (chart B hv))]

/-- Coefficient of `V_A` (B.10) at label `i` and flag `f` (`0 = g`, `1 = b0`, `2 = b1`):
`T^A_i K_i` at the good flag, `L_j` at label `0` and flag `b_j`, zero otherwise. -/
def coeffA (A : Fin 4 → Fin 5 → R) (i : Fin 5) : Fin 3 → R :=
  ![transA A i * labelK A i, if i = 0 then labelL A 0 else 0, if i = 0 then labelL A 1 else 0]

/-- Coefficient of `V_B` (B.10) at label `j`: `T^B_j Q_j`. -/
def coeffB (B : Fin 3 → Fin 5 → R) (j : Fin 5) : R := transB B j * labelQ B j

/-- `U_x` of (B.29): `U_2 = I`, `U_3 = g` (used for `x ∈ {2, 3}`). -/
def Ux (A : Fin 4 → Fin 5 → R) (x : Fin 4) : R := if x = 3 then reflg A else 1

/-- `V_y` of (B.29): `V_1 = V_h`, `V_2 = V_k` (used for `y ∈ {1, 2}`). -/
def Vy (B : Fin 3 → Fin 5 → R) (y : Fin 3) : R := if y = 2 then chart B kv else chart B hv

/-- `C_y = B_{y2} + B_{y3}` (B.30). -/
def Cy (B : Fin 3 → Fin 5 → R) (y : Fin 3) : R := B y 2 + B y 3

/-- Alice's pair projections `P0 = UV`, `P1 = UT`, `P2 = WV`, `P3 = WT`, `P4 = A04` (C.1). -/
def projP (A : Fin 4 → Fin 5 → R) : Fin 5 → R :=
  ![opU A * opV A, opU A * opT A, opW A * opV A, opW A * opT A, A 0 4]

end Circuit

/-- `r_x` of (B.29): `r_2 = 0`, `r_3 = 2` (used for `x ∈ {2, 3}`). -/
def rx (x : Fin 4) : Fin 5 := if x = 3 then 2 else 0

/-- The signs of (B.31): `s21 = −1`, `s31 = −1`, `s22 = +1`, `s32 = −1`. -/
def sxy (x : Fin 4) (y : Fin 3) : ℝ := if x = 2 ∧ y = 2 then 1 else -1

/-- `i ⊕ 1`: change the last binary digit of `i ∈ {0, 1, 2, 3}`. -/
def xor1 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
/-- `i ⊕ 2`: change the first binary digit of `i ∈ {0, 1, 2, 3}`. -/
def xor2 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
/-- `i ⊕ 3 = (i ⊕ 1) ⊕ 2`. -/
def xor3 : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- `V_A : H_A → ℂ⁵ ⊗ (H_A ⊗ ℂ³)` (B.10) as a matrix (label register first, flag last). -/
def VAmat {ιA : Type} [Fintype ιA] [DecidableEq ιA] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) :
    Matrix (Fin 5 × (ιA × Fin 3)) ιA ℂ :=
  Matrix.of fun p c => coeffA A p.1 p.2.2 p.2.1 c

/-- `V_B : H_B → ℂ⁵ ⊗ H_B` (B.10) as a matrix (label register first). -/
def VBmat {ιB : Type} [Fintype ιB] [DecidableEq ιB] (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ) :
    Matrix (Fin 5 × ιB) ιB ℂ :=
  Matrix.of fun p c => coeffB B p.1 p.2 c

/-- A projective measurement family: every `A x a` is a Hermitian idempotent and
`Σ_a A x a = I` for every question `x`. -/
def IsPVMFamily {X ι : Type} [Fintype ι] [DecidableEq ι] (A : X → Fin 5 → Matrix ι ι ℂ) : Prop :=
  (∀ x a, (A x a).IsHermitian ∧ A x a * A x a = A x a) ∧ ∀ x, ∑ a, A x a = 1

open Classical in
/-- The loss `Σ_{w(x,y,a,b)=0} ‖(A_xa ⊗ B_yb ⊗ I) Ω‖²` of (B.1). -/
def lossSum {ιA ιB ιE : Type} [Fintype ιA] [Fintype ιB] [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (Ω : (ιA × ιB) × ιE → ℂ) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, if win x y a b then 0 else vnorm (jointOp (A x a) (B y b) *ᵥ Ω) ^ 2

/-! ### Operator version (Lemma D.2) -/

section Operators

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Classical in
/-- `h_loss = (1/12) Σ_{w(x,y,a,b)=0} a_xa b_yb` (D.2). -/
def hLoss (a : Fin 4 → Fin 5 → H →L[ℂ] H) (b : Fin 3 → Fin 5 → H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 12 : ℂ) • ∑ x, ∑ y, ∑ α, ∑ β, if win x y α β then 0 else a x α * b y β

/-- The joint isometry column `V` of Lemma D.2: the coefficient of `|i⟩_A |j⟩_B |f⟩` is the product
`c_A(i, f) c_B(j)` of the (commuting) coefficients of `V_A` and `V_B` (B.10), so that
`(V ζ)(i, j, f) = c_A(i, f) c_B(j) ζ`. -/
def jointCol (a : Fin 4 → Fin 5 → H →L[ℂ] H) (b : Fin 3 → Fin 5 → H →L[ℂ] H)
    (i j : Fin 5) (f : Fin 3) : H →L[ℂ] H :=
  coeffA a i f * coeffB b j

end Operators

end

end SelfTestG5


