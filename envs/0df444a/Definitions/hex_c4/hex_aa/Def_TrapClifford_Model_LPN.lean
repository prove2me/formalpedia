-- Prove2me | Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
-- name    : TrapClifford_Model_LPN
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:00.267006+00:00
-- url     : https://prove2.me/theorems/c4aa8d40-b399-5871-9af2-3a486c5ac99f
-- title:
--   Matrix classes, $\mathrm{Ber}_{\mathbb F_q}(\varepsilon)$, the family $\mathcal Q_n$ and the (dual) ring-LPN conjectures 2.4, 2.5
-- statement:
--   **Matrix classes** (Section 1.3). Over $\mathbb F_q$: $U_n$ and $L_n$ are the upper and lower triangular $n\times n$ matrices. $U^\circ_n$ and $L^\circ_n$ are the strictly triangular ones ($U_{ii}=0$). $U^*_n$ and $L^*_n$ are the invertible triangular ones ($U_{ii}\neq0$). $\mathrm{Sym}_n=\{M:M^T=M\}$, $\mathrm{GL}(n,\mathbb F_q)=\{M:\det M\neq0\}$, $S_n$ is the set of permutation matrices, and $\mathrm{Mat}_{n\times m}(\mathbb F_q)$ is the set of all $n\times m$ matrices.
--
--   **Noise.** $\mathrm{Ber}_{\mathbb F_q}(\varepsilon)$ outputs $0$ with probability $1-\varepsilon$ and a uniform element of $\mathbb F_q\setminus\{0\}$ with probability $\varepsilon$. Independent samples form vectors and matrices.
--
--   **Quasi-cyclic matrices** (p. 7). $\mathcal Q_n=\{[I_n\mid C]\}$ with $C$ an $n\times n$ circulant matrix, $C_{ij}=c_{(i-j)\bmod n}$. Multiplication by $C$ is multiplication by $c(x)$ in $\mathbb F_q[x]/(x^n-1)$.
--
--   **Experiments.** In the real experiment the distinguisher receives $(Q,Qe)$ with $Q\leftarrow\mathrm{Unif}(\mathcal Q_n)$ and $e\leftarrow\mathrm{Ber}_{\mathbb F_q}(\varepsilon(n))^{2n}$. In the ideal one it receives $(Q,u)$ with $u\leftarrow\mathrm{Unif}(\mathbb F_q^n)$. All samples are independent, and $Q$ is given by its explicit entries. A rate is **admissible** if $0<\varepsilon(n)<\tfrac14$ for all $n$ and $n\varepsilon(n)/\log^2 n\to\infty$.
--
--   1. **Conjecture 2.4 (standard dual ring-LPN).** For every admissible $\varepsilon$, the two experiments are computationally indistinguishable against QPT distinguishers.
--   2. **Conjecture 2.5 (strong dual ring-LPN).** There is $\alpha\in(0,1)$ such that for every admissible $\varepsilon$, every quantum algorithm $A$ run within $2^{(n\varepsilon(n))^\alpha}$ steps satisfies, for all sufficiently large $n$,
--   $$\Bigl|\Pr[A(Q,Qe)=1]-\Pr[A(Q,u)=1]\Bigr|\le2^{-(n\varepsilon(n))^\alpha}.$$
--   3. **Nonuniform variant** (footnote 6). The same bound holds when $A$ also receives an arbitrary classical advice string depending on $n$.
--
--   These are the hypotheses of every conditional result of the paper. No statement of the mission assumes the existence of a trapdoored distribution.
--
--   **Formalization Note** "For a suitable noise rate" is read as every admissible rate: the proof of Lemma 2.8 applies the conjecture to all of them. Hardness at a single rate is also available, for Lemma 2.6. A rate outside $[0,1]$ is clipped, which never happens for admissible rates.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Section 1.3 (p. 5); Section 2.2 (pp. 6–8), Conjectures 2.4, 2.5; footnote 6 (p. 22)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit

set_option autoImplicit false

open scoped ENNReal
open Matrix Filter

namespace TrapClifford

/-!
# Matrix classes, Bernoulli noise, the family `Q_n` and the (dual) ring-LPN conjectures

Hhan–Lee, arXiv:2610.01848v1, Section 1.3 (p. 5) and Section 2.2 (pp. 6–8),
Conjectures 2.4 and 2.5.
-/

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-! ## Matrix classes (Section 1.3, p. 5) -/

/-- `U_n`: upper-triangular `n × n` matrices. -/
def upperTri (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) := {U | ∀ i j, j < i → U i j = 0}

/-- `L_n`: lower-triangular `n × n` matrices. -/
def lowerTri (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) := {U | ∀ i j, i < j → U i j = 0}

/-- `U°_n`: strictly upper-triangular matrices (`U_ii = 0`). -/
def strictUpper (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {U | U ∈ upperTri F n ∧ ∀ i, U i i = 0}

/-- `L°_n`: strictly lower-triangular matrices. -/
def strictLower (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {U | U ∈ lowerTri F n ∧ ∀ i, U i i = 0}

/-- `U*_n`: invertible upper-triangular matrices (`U_ii ≠ 0`). -/
def invUpper (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {U | U ∈ upperTri F n ∧ ∀ i, U i i ≠ 0}

/-- `L*_n`: invertible lower-triangular matrices. -/
def invLower (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {U | U ∈ lowerTri F n ∧ ∀ i, U i i ≠ 0}

/-- `Sym_n`: symmetric matrices. -/
def symMat (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) := {M | Mᵀ = M}

/-- `GL(n, F_q)`: invertible matrices. -/
def glMat (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) := {M | IsUnit M.det}

/-- `S_n`: permutation matrices. -/
def permMats (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {P | ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix F}

/-- All `n × m` matrices `Mat_{n×m}(F_q)`. -/
def allMat (n m : ℕ) : Set (Matrix (Fin n) (Fin m) F) := Set.univ

/-! ## Distributions -/

variable {F}

/-- A biased coin: `true` with probability `p` clipped to `[0, 1]`. -/
noncomputable def coin (p : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (min (max p 0) 1)
    else 1 - ENNReal.ofReal (min (max p 0) 1)) (by
      rw [Fintype.sum_bool]
      simp only [if_true]
      exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr (min_le_right _ _)))

variable (F)

/-- The uniform distribution on `F_q \ {0}`. -/
noncomputable def unifNonzero : PMF F := (PMF.uniformOfFintype Fˣ).map fun u => (u : F)

/-- `Ber_{F_q}(ε)`: `0` with probability `1 − ε`, otherwise uniform on `F_q \ {0}` (p. 5).
(For `ε ∉ [0,1]` the rate is clipped to `[0,1]`; the paper uses only `ε ∈ (0,1)`.) -/
noncomputable def ber (ε : ℝ) : PMF F :=
  (coin ε).bind fun b => if b then unifNonzero F else PMF.pure 0

variable {F}

/-- `k` independent samples of `p`, as a function `Fin k → α`. -/
noncomputable def iid {α : Type} (p : PMF α) : (k : ℕ) → PMF (Fin k → α)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => p.bind fun a => (iid p k).map fun f => Fin.cons a f

/-- An `a × b` matrix with independent entries distributed as `p`. -/
noncomputable def iidMat {α : Type} (p : PMF α) (a b : ℕ) : PMF (Matrix (Fin a) (Fin b) α) :=
  (iid (iid p b) a).map fun f => Matrix.of f

/-! ## The quasi-cyclic family `Q_n` (p. 7) -/

/-- The quasi-cyclic matrix `[I_n | C] ∈ Mat_{n×2n}(F_q)` with `C` the circulant matrix with first
column `c` (`C_ij = c_{(i − j) mod n}`, i.e. multiplication by `c(x)` in `F_q[x]/(x^n − 1)`). -/
def qcMat {n : ℕ} (c : Fin n → F) : Matrix (Fin n) (Fin (n + n)) F :=
  Matrix.of fun i j => Fin.addCases (fun j₁ => (1 : Matrix (Fin n) (Fin n) F) i j₁)
    (fun j₂ => Matrix.circulant c i j₂) j

variable (F)

/-- `Q_n = {[I_n | C] : C an n × n circulant matrix}`. -/
def qcFamily (n : ℕ) : Set (Matrix (Fin n) (Fin (n + n)) F) := Set.range fun c : Fin n → F => qcMat c

/-- The real dual ring-LPN experiment at noise rate `ε`: the distinguisher receives
`(Q, Qe)` with `Q ← Unif(Q_n)` (`c` uniform) and `e ← Ber_{F_q}(ε(n))^{2n}` independent, as the
input `[n] ++ Q ++ Qe` (explicit entries). -/
noncomputable def lpnReal (ε : ℕ → ℝ) : InputLaw :=
  pmfLaw (X := fun n => (Fin n → F) × (Fin (n + n) → F))
    (fun n => (PMF.uniformOfFintype (Fin n → F)).bind fun c =>
      (iid (ber F (ε n)) (n + n)).map fun e => (c, e))
    (fun n p => n :: (encMat (qcMat p.1) ++ encVec (qcMat p.1 *ᵥ p.2)))

/-- The ideal experiment: `(Q, u)` with `Q ← Unif(Q_n)` and `u ← Unif(F_q^n)` independent. -/
noncomputable def lpnIdeal : InputLaw :=
  pmfLaw (X := fun n => (Fin n → F) × (Fin n → F))
    (fun n => (PMF.uniformOfFintype (Fin n → F)).bind fun c =>
      (PMF.uniformOfFintype (Fin n → F)).map fun u => (c, u))
    (fun n p => n :: (encMat (qcMat p.1) ++ encVec p.2))

/-- An admissible noise rate (Conjectures 2.4, 2.5): `0 < ε(n) < 1/4` and
`n ε(n) / log² n → ∞`. -/
def AdmissibleRate (ε : ℕ → ℝ) : Prop :=
  (∀ n, 0 < ε n ∧ ε n < 1 / 4) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ε n / Real.logb 2 n ^ 2) atTop atTop

/-- Conjecture 2.4 at one noise rate `ε`: every QPT distinguisher has negligible advantage in
distinguishing `(Q, Qe)` from `(Q, u)`. -/
def LPNHardAt (ε : ℕ → ℝ) : Prop := CompIndist (lpnReal F ε) (lpnIdeal F)

/-- **Conjecture 2.4 (standard ring-LPN assumption in dual form)**, p. 7, read for every
admissible noise rate. -/
def StdLPN : Prop := ∀ ε : ℕ → ℝ, AdmissibleRate ε → LPNHardAt F ε

/-- The time budget `⌊2^{(n ε(n))^α}⌋` of Conjecture 2.5. -/
noncomputable def strongBudget (α : ℝ) (ε : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ (((n : ℝ) * ε n) ^ α)⌋₊

/-- Conjecture 2.5 with constant `α`: for every admissible noise rate `ε`, every quantum
algorithm run within `2^{(nε(n))^α}` steps has advantage at most `2^{−(nε(n))^α}` for all
sufficiently large `n`. -/
def StrongLPNAt (α : ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, AdmissibleRate ε → ∀ A : QAlg, ∃ N : ℕ, ∀ n ≥ N,
    advantage A (strongBudget α ε n) (lpnReal F ε) (lpnIdeal F) n ≤
      (2 : ℝ) ^ (-(((n : ℝ) * ε n) ^ α))

/-- **Conjecture 2.5 (strong ring-LPN assumption in dual form)**, pp. 7–8: there is a constant
`α ∈ (0,1)` with `StrongLPNAt α`. -/
def StrongLPN : Prop := ∃ α : ℝ, 0 < α ∧ α < 1 ∧ StrongLPNAt F α

/-- The nonuniform variant of Conjecture 2.5 (footnote 6, p. 22): the same bound for quantum
algorithms that receive, in front of their input, an arbitrary classical advice string `adv n`
depending only on `n`. -/
def NonuniformStrongLPNAt (α : ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, AdmissibleRate ε → ∀ (A : QAlg) (adv : ℕ → List ℕ), ∃ N : ℕ, ∀ n ≥ N,
    advantage A (strongBudget α ε n) (adviceLaw adv (lpnReal F ε)) (adviceLaw adv (lpnIdeal F)) n ≤
      (2 : ℝ) ^ (-(((n : ℝ) * ε n) ^ α))

/-- The nonuniform strong (dual) ring-LPN assumption used in Section 4.2 (footnote 6). -/
def NonuniformStrongLPN : Prop := ∃ α : ℝ, 0 < α ∧ α < 1 ∧ NonuniformStrongLPNAt F α

end TrapClifford


