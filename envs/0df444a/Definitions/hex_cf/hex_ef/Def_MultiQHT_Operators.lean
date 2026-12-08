-- Prove2me | Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
-- name    : MultiQHT_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:01.31402+00:00
-- url     : https://prove2.me/theorems/cfefb3e9-4003-57e3-aa12-4c00b3ccc469
-- title:
--   Noncommutative min/max (18)–(19), POVM errors Err and Err⋆ (13)–(14), eigenbases, Nussbaum–Szkoła distributions (Definition 2.1), harmonic mean HM_s (Definition 4.1) and the objects of Proposition C.1
-- statement:
--   Let $E$ be a complex Hilbert space and $A,B,A_i$ bounded operators on $E$ (in every theorem: positive semidefinite and trace class).
--
--   1. **(18)–(19).** $A\wedge B=\tfrac12(A+B-|A-B|)$ and $A\vee B=\tfrac12(A+B+|A-B|)$ with $|X|=(X^\dagger X)^{1/2}$.
--   2. **(13)–(14).** A POVM is $\{\Lambda_i\}_{i=1}^M$ with $\Lambda_i\ge0$, $\sum_i\Lambda_i=\mathbf 1$; $\mathrm{Err}(A_1,\dots,A_M;\{\Lambda_i\})=\sum_i\operatorname{Re}\operatorname{Tr}[A_i(\mathbf 1-\Lambda_i)]$ and $\mathrm{Err}^\star(A_1,\dots,A_M)=\inf_{\text{POVM}}\mathrm{Err}$. The pairs $\{(i,j):1\le i<j\le M\}$ form `pairsLT M`.
--   3. **Eigenbases.** A complete orthonormal eigenbasis of $A$ is a Hilbert basis $(u_i)_{i\in\iota}$ with real $a_i$ and $Au_i=a_iu_i$ for all $i$ (zero eigenvalues included).
--   4. **Definition 2.1.** For eigenbases $(u,a)$ of $A$ and $(v,b)$ of $B$: $P(i,j)=a_i|\langle u_i|v_j\rangle|^2$, $Q(i,j)=b_j|\langle u_i|v_j\rangle|^2$ (functions on index pairs; the paper writes them as diagonal operators). $\operatorname{Tr}[P\wedge Q]=\sum\min(P,Q)$, which by (17) is the classical $\mathrm{Err}^\star(P,Q)$.
--   5. **(60)–(61).** $x\,!_s\,y=xy/(sx+(1-s)y)$, and $0$ when $xy=0$ (footnote 2); $\operatorname{Tr}[P\,!_s\,Q]=\sum P\,!_s\,Q$ and $\mathrm{HM}_s(A,B)=\operatorname{Tr}[P\,!_s\,Q]=\sum_{i,j}\frac{a_ib_j}{sa_i+(1-s)b_j}|\langle u_i|v_j\rangle|^2$.
--   6. **Appendix C, D.** For $y_{ij}=\langle u_i|Y|v_j\rangle$, with pseudo-inverses (12):
--      - $\operatorname{Tr}[Y^\dagger A^{-1}Y]=\sum_{a_i\ne0}|y_{ij}|^2/a_i$ and $\operatorname{Tr}[YB^{-1}Y^\dagger]=\sum_{b_j\ne0}|y_{ij}|^2/b_j$;
--      - $\operatorname{Tr}[Y^\dagger A^{-r}YB^{-t}]=\sum_{a_i\ne0,b_j\ne0}|y_{ij}|^2a_i^{-r}b_j^{-t}$, all in $[0,\infty]$.
--      - $\langle A,(s\mathcal L_A+(1-s)\mathcal R_B)^{-1}(B)\rangle=\sum_{i,j}a_iz_{ij}\overline{\langle u_i|v_j\rangle}$ with $z_{ij}=b_j\langle u_i|v_j\rangle/(sa_i+(1-s)b_j)$ ($0$ when the denominator vanishes).
--      - $W$ is a support-selected Sylvester solution when $sAW+(1-s)WB=AB$ and $W=A^0WB^0$.
--
--   **Formalization Note** The modulus is `CFC.abs`; $A^0$ is the published `supportProj`. Pseudo-inverse quadratic forms are evaluated in the eigenbases: in infinite dimension the pseudo-inverse is unbounded, and the trace $\sum_j\langle Yv_j,A^{-1}Yv_j\rangle$ is computed in the basis $v$. Real sums of nonnegative summable families are `tsum`s; they are summable whenever $A,B$ are trace class.
-- source:
--   arXiv:2606.06246v1, Section 2, (11)-(21), pp. 4-5; Definition 4.1, (60)-(61), p. 10; Appendix C, Proposition C.1 and its proof, pp. 23-25; (209), p. 26

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace
open scoped InnerProductSpace ComplexConjugate ENNReal

/-!
Operator layer for H.-C. Cheng and P.-C. Liu, *Multiple Quantum Hypothesis Testing: One-Shot
Pairwise Bounds and Sharp Asymptotics*, arXiv:2606.06246v1, Section 2 (pp. 4–6), Definition 4.1
(p. 10) and Appendix C (pp. 23–25).

Conventions.
* Operators are bounded operators `E →L[ℂ] E` on a complex Hilbert space; `0 ≤ A` is the Loewner
  order. Trace class and trace are the published `IsModulusTraceClass` / `basisOperatorTrace`
  (scalar field `ℂ`); the trace is basis independent on trace-class operators.
* `A^0` is the support projection `supportProj A` (published `QChernoff.Trace`), `A^s` is
  `qPow A s` (the CFC power for `s ≠ 0`, the support projection for `s = 0`), as in (12).
* Spectral decompositions `A = Σ_i a_i |u_i⟩⟨u_i|` (11), (20) are complete orthonormal eigenbases,
  zero eigenvalues included: a `HilbertBasis ι ℂ E` `u` and eigenvalues `a` with `A u_i = a_i u_i`
  (`IsEigenbasis`). Every theorem quantifies over all such eigenbases.
* Lean's inner product `⟪x, y⟫_ℂ` is conjugate linear in `x`, i.e. the paper's `⟨x|y⟩`.
-/

noncomputable section

namespace MultiQHT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- (18): the noncommutative minimum `A ∧ B = (A + B − |A − B|)/2`, with `|X| = CFC.abs X`
(the square root of `X† X`). -/
def opMin (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 / 2 : ℂ) • (A + B - CFC.abs (A - B))

/-- (19): the noncommutative maximum `A ∨ B = (A + B + |A − B|)/2`. -/
def opMax (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 / 2 : ℂ) • (A + B + CFC.abs (A - B))

/-- A POVM with `M` outcomes: `Λ_i ≥ 0` and `Σ_i Λ_i = 1` (Section 1, p. 2; (13)). -/
def IsPOVM {M : ℕ} (Λ : Fin M → E →L[ℂ] E) : Prop :=
  (∀ i, 0 ≤ Λ i) ∧ ∑ i, Λ i = 1

/-- (13): the error `Err(A_1, …, A_M; {Λ_i}) = Σ_i Tr[A_i (1 − Λ_i)]` (real part of the trace; the
trace is real for `A_i ≥ 0` trace class and `0 ≤ Λ_i ≤ 1`). -/
def povmErr {M : ℕ} (A : Fin M → E →L[ℂ] E) (Λ : Fin M → E →L[ℂ] E) : ℝ :=
  ∑ i, (basisOperatorTrace (A i * (1 - Λ i))).re

/-- (14): the optimal error `Err⋆(A_1, …, A_M) = inf_{POVM} Err(A_1, …, A_M; {Λ_i})`. For `M ≥ 1`
the set is nonempty (`Λ = (1, 0, …, 0)`) and, for `A_i ≥ 0` trace class, bounded below by `0`. -/
def errStar {M : ℕ} (A : Fin M → E →L[ℂ] E) : ℝ :=
  sInf {e : ℝ | ∃ Λ : Fin M → E →L[ℂ] E, IsPOVM Λ ∧ e = povmErr A Λ}

/-- The index set `{(i, j) : 1 ≤ i < j ≤ M}` of the pairwise sums in (24) and (25). -/
def pairsLT (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

/-- (11), (20): `u` is a complete orthonormal eigenbasis of `A` with eigenvalues `a`
(`A u_i = a_i u_i` for every `i`, zero eigenvalues included). -/
def IsEigenbasis {ι : Type*} (A : E →L[ℂ] E) (u : HilbertBasis ι ℂ E) (a : ι → ℝ) : Prop :=
  ∀ i, A (u i) = (a i : ℂ) • u i

/-- The overlap `|⟨u_i|v_j⟩|²`. -/
def overlap {ι κ : Type*} (u : HilbertBasis ι ℂ E) (v : HilbertBasis κ ℂ E) (i : ι) (j : κ) : ℝ :=
  ‖⟪u i, v j⟫_ℂ‖ ^ 2

/-- Definition 2.1, (21): the (non-normalized) Nussbaum–Szkoła distribution
`P(i, j) = a_i |⟨u_i|v_j⟩|²` of the pair `A = Σ a_i |u_i⟩⟨u_i|`, `B = Σ b_j |v_j⟩⟨v_j|`, as a function
on index pairs (the paper embeds it as a diagonal operator; the two are the same data). -/
def nsP {ι κ : Type*} (a : ι → ℝ) (u : HilbertBasis ι ℂ E) (v : HilbertBasis κ ℂ E) :
    ι × κ → ℝ :=
  fun ij => a ij.1 * overlap u v ij.1 ij.2

/-- Definition 2.1, (21): the Nussbaum–Szkoła distribution `Q(i, j) = b_j |⟨u_i|v_j⟩|²`. -/
def nsQ {ι κ : Type*} (u : HilbertBasis ι ℂ E) (b : κ → ℝ) (v : HilbertBasis κ ℂ E) :
    ι × κ → ℝ :=
  fun ij => b ij.2 * overlap u v ij.1 ij.2

/-- `Tr[P ∧ Q] = Σ_x min(P(x), Q(x))` for commuting diagonal operators `P, Q ≥ 0`; by the
Holevo–Helstrom formula (17) this is the classical optimal error `Err⋆(P, Q)`. -/
def classicalMinErr {X : Type*} (P Q : X → ℝ) : ℝ :=
  ∑' x, min (P x) (Q x)

/-- The scalar weighted harmonic mean `x !_s y = ((1 − s)/x + s/y)⁻¹ = x y /(s x + (1 − s) y)` of
(60), with the value `0` when `x y = 0` (footnote 2 on p. 10, for `s ∈ (0, 1)`). -/
def hmean (s x y : ℝ) : ℝ :=
  if x * y = 0 then 0 else x * y / (s * x + (1 - s) * y)

/-- `Tr[P !_s Q] = Σ_x P(x) !_s Q(x)` for commuting diagonal operators `P, Q ≥ 0`. -/
def classicalHM {X : Type*} (s : ℝ) (P Q : X → ℝ) : ℝ :=
  ∑' x, hmean s (P x) (Q x)

/-- Definition 4.1, (61): the Petz–Nussbaum–Szkoła harmonic mean
`HM_s(A, B) = Tr[P !_s Q] = Σ_{i,j} a_i b_j /(s a_i + (1 − s) b_j) |⟨u_i|v_j⟩|²` of the pair with
eigenbases `(u, a)` of `A` and `(v, b)` of `B`. -/
def harmonicMean {ι κ : Type*} (s : ℝ) (a : ι → ℝ) (u : HilbertBasis ι ℂ E) (b : κ → ℝ)
    (v : HilbertBasis κ ℂ E) : ℝ :=
  classicalHM s (nsP a u v) (nsQ u b v)

/-- The matrix element `y_ij = ⟨u_i|Y|v_j⟩` of an operator in the rank-one basis `|u_i⟩⟨v_j|`. -/
def coef {ι κ : Type*} (u : HilbertBasis ι ℂ E) (v : HilbertBasis κ ℂ E) (Y : E →L[ℂ] E)
    (i : ι) (j : κ) : ℂ :=
  ⟪u i, Y (v j)⟫_ℂ

/-- `Tr[Y† A⁻¹ Y] = Σ_{i,j : a_i ≠ 0} |⟨u_i|Y|v_j⟩|² / a_i ∈ [0, ∞]` with the pseudo-inverse `A⁻¹`
(12) and the trace taken in the orthonormal basis `v` (Proposition C.1 (ii), p. 25). The value
`+∞` is allowed: in infinite dimension the pseudo-inverse is unbounded. -/
def quadLeftInv {ι κ : Type*} (a : ι → ℝ) (u : HilbertBasis ι ℂ E) (v : HilbertBasis κ ℂ E)
    (Y : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' ij : ι × κ, if a ij.1 = 0 then 0 else ENNReal.ofReal (‖coef u v Y ij.1 ij.2‖ ^ 2 / a ij.1)

/-- `Tr[Y B⁻¹ Y†] = Σ_{i,j : b_j ≠ 0} |⟨u_i|Y|v_j⟩|² / b_j ∈ [0, ∞]` with the pseudo-inverse `B⁻¹`
(Proposition C.1 (ii), p. 25). -/
def quadRightInv {ι κ : Type*} (u : HilbertBasis ι ℂ E) (b : κ → ℝ) (v : HilbertBasis κ ℂ E)
    (Y : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' ij : ι × κ, if b ij.2 = 0 then 0 else ENNReal.ofReal (‖coef u v Y ij.1 ij.2‖ ^ 2 / b ij.2)

/-- `Tr[Y† A^{−r} Y B^{−t}] = Σ_{i,j : a_i ≠ 0, b_j ≠ 0} |⟨u_i|Y|v_j⟩|² a_i^{−r} b_j^{−t} ∈ [0, ∞]`
with negative powers taken in the pseudo-inverse sense (12) (`x^{−0} = 1` on the support), as in
Proposition D.1 (209). -/
def quadPowInv {ι κ : Type*} (r t : ℝ) (a : ι → ℝ) (u : HilbertBasis ι ℂ E) (b : κ → ℝ)
    (v : HilbertBasis κ ℂ E) (Y : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' ij : ι × κ, if a ij.1 = 0 ∨ b ij.2 = 0 then 0 else
    ENNReal.ofReal (‖coef u v Y ij.1 ij.2‖ ^ 2 * a ij.1 ^ (-r) * b ij.2 ^ (-t))

/-- The Hilbert–Schmidt pairing `⟨A, (s L_A + (1 − s) R_B)⁻¹(B)⟩ = Tr[A Z]` of (200), where
`Z = (s L_A + (1 − s) R_B)⁻¹(B)` is computed in the rank-one eigenbasis `|u_i⟩⟨v_j|` that
diagonalizes `M_s = s L_A + (1 − s) R_B` (p. 24): `z_ij = b_j ⟨u_i|v_j⟩ /(s a_i + (1 − s) b_j)`
(pseudo-inverse: `0` when `s a_i + (1 − s) b_j = 0`), and `Tr[A Z] = Σ_{i,j} a_i z_ij ⟨v_j|u_i⟩`. -/
def sylvesterPairing {ι κ : Type*} (s : ℝ) (a : ι → ℝ) (u : HilbertBasis ι ℂ E) (b : κ → ℝ)
    (v : HilbertBasis κ ℂ E) : ℂ :=
  ∑' ij : ι × κ,
    (a ij.1 : ℂ) *
      (if s * a ij.1 + (1 - s) * b ij.2 = 0 then 0 else
        (b ij.2 : ℂ) * ⟪u ij.1, v ij.2⟫_ℂ / ((s * a ij.1 + (1 - s) * b ij.2 : ℝ) : ℂ)) *
      conj ⟪u ij.1, v ij.2⟫_ℂ

/-- Proposition C.1 (i): `W` solves the Sylvester equation `s A W + (1 − s) W B = A B` and satisfies
the support condition `W = A⁰ W B⁰`. -/
def IsSupportSylvester (s : ℝ) (A B W : E →L[ℂ] E) : Prop :=
  (s : ℂ) • (A * W) + ((1 - s : ℝ) : ℂ) • (W * B) = A * B ∧
    W = supportProj A * W * supportProj B

end MultiQHT


