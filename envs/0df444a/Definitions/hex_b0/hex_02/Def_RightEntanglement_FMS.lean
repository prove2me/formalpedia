-- Prove2me | Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS
-- name    : RightEntanglement_FMS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:21.551552+00:00
-- url     : https://prove2.me/theorems/b00235c3-3e59-5e98-93a1-a84d67a5815e
-- title:
--   The Flagged Magic-Square game $G_{\mathrm{FMS}}$, the strategy of Section 3.2 and the state $|\chi_{\mathrm{FMS}}\rangle$
-- statement:
--   **Questions** $X=\{R_1,R_2,R_3,T_0,T_1\}$, $Y=\{C_1,C_2,C_3,U_0,U_1\}$, uniform distribution $1/25$.
--
--   **Answers** (five per question): $R_i$: $\perp$ and the four valid row answers; $C_j$: $\perp$ and the four valid column-$j$ answers; $T_x$: $+1$, $-1$ and the three valid $C_1$ answers other than $c_x$ (keeping their $C_1$ labels); $U_y$: $+1$, $-1$ and the three valid $R_1$ answers other than $r_y$. They are encoded as $\{0,\dots,4\}$ with a fixed per-question meaning.
--
--   **Rules** (table (10)): $(R_i,C_j)$: $(\perp,\perp)$ wins, exactly one $\perp$ loses, $s,t$ win iff $s_j=t_i$. $(T_x,C_1)$, CalA($x$): win iff ($a$ a sign and $b\in\{\perp,c_x\}$) or ($a$ a Magic-Square answer and $a=b$). $(R_1,U_y)$, CalB($y$): win iff ($b$ a sign and $a\in\{\perp,r_y\}$) or ($b$ a Magic-Square answer and $b=a$). $(T_x,U_y)$: two signs win iff $ab=(-1)^{xy}$ (11); any Magic-Square answer wins. All other cells are free.
--
--   **Strategy of Section 3.2.** $H=\mathbb C|\perp\rangle\oplus(\mathbb C^2\otimes\mathbb C^2)$,
--   $$|\psi\rangle=\tfrac13|\perp,\perp\rangle+\tfrac{\sqrt2}{3}\sum_{z\in\{0,1\}^2}|z,z\rangle\quad(12).$$
--   Alice's effects $M^q_a$: for $R_i$, $|\perp\rangle\langle\perp|$ and the row-$i$ spectral projections; for $T_x$, $|t^a_x\rangle\langle t^a_x|$ with $|t^a_x\rangle=(|\perp\rangle+a|c_x\rangle)/\sqrt2$ (13) and the other three $C_1$ projections. Bob's unconjugated effects $N^r_b$: for $C_j$, $|\perp\rangle\langle\perp|$ and the column-$j$ projections; for $U_y$, $|u^b_y\rangle\langle u^b_y|$ with $|u^b_y\rangle=(|\perp\rangle+b|r_y\rangle)/\sqrt2$ (14) and the other three $R_1$ projections. Bob physically measures the complex conjugates $\overline{N^r_b}$ (B.1).
--
--   $|\chi_{\mathrm{FMS}}\rangle=(1+4\sqrt2)^{-1/2}\big(|\perp,\perp\rangle+2^{1/4}\sum_z|z,z\rangle\big)$ (33).
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Section 3.1, pp. 8-10, table (10), (11); Section 3.2, p. 10, (12)-(14); B.1, p. 19; Corollary 8, (33), p. 16

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games
import Definitions.hex_89.hex_cf.Def_RightEntanglement_MagicSquare

open scoped Matrix

namespace RightEntanglement

/-!
# The Flagged Magic-Square game `G_FMS` and its five-dimensional strategy

L. Mančinska, arXiv:2610.06512v1, Section 3.1 (pp. 8-10, table (10), rule (11)), Section 3.2
(p. 10, Eqs. (12)-(14)), Appendix B.1 (p. 19), Corollary 8 (p. 16, Eq. (33)).

**Questions.** `QA = {R_1, R_2, R_3, T_0, T_1}` (Alice), `QB = {C_1, C_2, C_3, U_0, U_1}` (Bob);
`π` is uniform, `1/25`.

**Answers.** Every question has exactly five answers, encoded as `Fin 5` with a per-question meaning
`decA`, `decB` (a decoded answer is the flag `⊥`, a sign `±1` or a Magic-Square sign triple):
* `R_i`: `0 ↦ ⊥`, `k + 1 ↦ rowTriple k` (the four valid row answers);
* `C_j`: `0 ↦ ⊥`, `k + 1 ↦ colTriple j k` (the four valid column-`j` answers);
* `T_x`: `0 ↦ +1`, `1 ↦ −1`, `2, 3, 4 ↦` the three valid `C_1` answers other than `c_x`
  (keeping their `C_1` labels);
* `U_y`: `0 ↦ +1`, `1 ↦ −1`, `2, 3, 4 ↦` the three valid `R_1` answers other than `r_y`.
So `Γ_FMS` has `5·5 + 5·5 = 50` vertices.

**Rules** (table (10)): `MS` on `(R_i, C_j)` (`(⊥,⊥)` wins, exactly one `⊥` loses, `s, t` win iff
`s_j = t_i`); `CalA(x)` on `(T_x, C_1)`; `CalB(y)` on `(R_1, U_y)`; `CHSH′(x, y)` on `(T_x, U_y)`
(two signs win iff `ab = (−1)^{xy}`, any Magic-Square answer wins); every other cell is free.

**Strategy of Section 3.2.** `H = ℂ|⊥⟩ ⊕ (ℂ² ⊗ ℂ²)`, indexed by `Option Q2` (`none = ⊥`).
`psiFMS = (1/3)|⊥,⊥⟩ + (√2/3) ∑_z |z, z⟩` (12). `idealM q a = M^q_a` (Alice) and `idealN r b = N^r_b`
(Bob, unconjugated; Bob's physical effects are the entrywise conjugates), with the bridge vectors
`tvec x a = (|⊥⟩ + a|c_x⟩)/√2` (13) and `uvec y b = (|⊥⟩ + b|r_y⟩)/√2` (14).
`chiFMS` is the state (33).
-/

/-- Alice's questions `R_1, R_2, R_3, T_0, T_1`. -/
inductive QA
  | R (i : Fin 3)
  | T (x : Fin 2)
  deriving DecidableEq, Fintype

/-- Bob's questions `C_1, C_2, C_3, U_0, U_1`. -/
inductive QB
  | C (j : Fin 3)
  | U (y : Fin 2)
  deriving DecidableEq, Fintype

/-- A decoded answer: the flag `⊥`, a sign, or a Magic-Square sign triple. -/
inductive Dec
  | flag
  | sign (a : ℤˣ)
  | ms (s : Fin 3 → ℤˣ)

/-- The index in `rowTriple` of the `m`-th valid `C_1`/`R_1` answer other than the distinguished
answer number `x` (`x = 0 ↦ 1, 2, 3`; `x = 1 ↦ 0, 2, 3`). -/
def bridgeIdx (x : Fin 2) (k : Fin 5) : Fin 4 :=
  (x.castSucc.castSucc).succAbove ⟨k.val - 2, by have := k.isLt; omega⟩

/-- The meaning of Alice's answer `k : Fin 5` to question `q`. -/
def decA : QA → Fin 5 → Dec
  | .R _, k => if h : k = 0 then .flag else .ms (rowTriple (k.pred h))
  | .T x, k => if k = 0 then .sign 1 else if k = 1 then .sign (-1) else .ms (rowTriple (bridgeIdx x k))

/-- The meaning of Bob's answer `k : Fin 5` to question `r`. -/
def decB : QB → Fin 5 → Dec
  | .C j, k => if h : k = 0 then .flag else .ms (colTriple j (k.pred h))
  | .U y, k => if k = 0 then .sign 1 else if k = 1 then .sign (-1) else .ms (rowTriple (bridgeIdx y k))

/-- Alice calibration `CalA(x)` on `(T_x, C_1)`. -/
def calA (x : Fin 2) : Dec → Dec → Bool
  | .sign _, .flag => true
  | .sign _, .ms t => decide (t = cStr x)
  | .ms s, .ms t => decide (s = t)
  | _, _ => false

/-- Bob calibration `CalB(y)` on `(R_1, U_y)`. -/
def calB (y : Fin 2) : Dec → Dec → Bool
  | .flag, .sign _ => true
  | .ms s, .sign _ => decide (s = rStr y)
  | .ms s, .ms t => decide (s = t)
  | _, _ => false

/-- The verification rules of table (10) on decoded answers. -/
def fmsWin : QA → QB → Dec → Dec → Bool
  | .R _, .C _, .flag, .flag => true
  | .R i, .C j, .ms s, .ms t => decide (s j = t i)
  | .R _, .C _, _, _ => false
  | .T x, .C j, da, db => if j = 0 then calA x da db else true
  | .R i, .U y, da, db => if i = 0 then calB y da db else true
  | .T x, .U y, .sign a, .sign b => decide (a * b = sxy x y)
  | .T _, .U _, _, _ => true

/-- The Flagged Magic-Square game `G_FMS`, uniform distribution on `QA × QB`. -/
noncomputable def gFMS : Game QA QB (Fin 5) (Fin 5) where
  π _ _ := 1 / 25
  V q r a b := fmsWin q r (decA q a) (decB r b)

/-- The local space `H = ℂ|⊥⟩ ⊕ (ℂ² ⊗ ℂ²)`; `none` is `⊥`. -/
abbrev HF := Option Q2

/-- `|⊥⟩⟨⊥|`. -/
def flagProj : Matrix HF HF ℂ := fun h h' => if h = none ∧ h' = none then 1 else 0

/-- Embedding of an operator on `ℂ² ⊗ ℂ²` into `H` (zero on `|⊥⟩`). -/
def emb (P : Matrix Q2 Q2 ℂ) : Matrix HF HF ℂ := fun h h' =>
  match h, h' with
  | some u, some u' => P u u'
  | _, _ => 0

/-- `|t^a_x⟩ = (|⊥⟩ + a|c_x⟩)/√2` (13). -/
noncomputable def tvec (x : Fin 2) (a : ℤˣ) : HF → ℂ := fun h =>
  match h with
  | none => 1 / (Real.sqrt 2 : ℂ)
  | some u => signC a * cvec x u / (Real.sqrt 2 : ℂ)

/-- `|u^b_y⟩ = (|⊥⟩ + b|r_y⟩)/√2` (14). -/
noncomputable def uvec (y : Fin 2) (b : ℤˣ) : HF → ℂ := fun h =>
  match h with
  | none => 1 / (Real.sqrt 2 : ℂ)
  | some u => signC b * rvec y u / (Real.sqrt 2 : ℂ)

/-- The rank-one projector `|v⟩⟨v|`. -/
def ketBra {κ : Type*} (v : κ → ℂ) : Matrix κ κ ℂ := Matrix.vecMulVec v (star v)

/-- Alice's ideal effects `M^q_a` (Section 3.2). -/
noncomputable def idealM (q : QA) (k : Fin 5) : Matrix HF HF ℂ :=
  match q, decA q k with
  | .R _, .flag => flagProj
  | .R i, .ms s => emb (rowProj i s)
  | .T x, .sign a => ketBra (tvec x a)
  | .T _, .ms s => emb (colProj 0 s)
  | _, _ => 0

/-- Bob's ideal effects `N^r_b` in the unconjugated picture (Section 3.2, B.1); Bob physically
measures their entrywise complex conjugates. -/
noncomputable def idealN (r : QB) (k : Fin 5) : Matrix HF HF ℂ :=
  match r, decB r k with
  | .C _, .flag => flagProj
  | .C j, .ms t => emb (colProj j t)
  | .U y, .sign b => ketBra (uvec y b)
  | .U _, .ms s => emb (rowProj 0 s)
  | _, _ => 0

/-- Entrywise complex conjugate of a matrix. -/
def conjEff {κ : Type*} (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := M.map (starRingEnd ℂ)

/-- The shared state (12): `|ψ⟩ = (1/3)|⊥,⊥⟩ + (√2/3) ∑_{z ∈ {0,1}²} |z, z⟩`. -/
noncomputable def psiFMS : HF × HF → ℂ := fun p =>
  match p with
  | (none, none) => 1 / 3
  | (some u, some u') => if u = u' then (Real.sqrt 2 : ℂ) / 3 else 0
  | _ => 0

/-- The state (33): `|χ_FMS⟩ = (1 + 4√2)^{-1/2} (|⊥,⊥⟩ + 2^{1/4} ∑_z |z, z⟩)`. -/
noncomputable def chiFMS : HF × HF → ℂ := fun p =>
  match p with
  | (none, none) => ((1 / Real.sqrt (1 + 4 * Real.sqrt 2) : ℝ) : ℂ)
  | (some u, some u') =>
      if u = u' then (((2 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (1 + 4 * Real.sqrt 2) : ℝ) : ℂ) else 0
  | _ => 0

end RightEntanglement


