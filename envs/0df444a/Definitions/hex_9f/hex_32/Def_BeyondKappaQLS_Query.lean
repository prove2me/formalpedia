-- Prove2me | Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
-- name    : BeyondKappaQLS_Query
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:08.830939+00:00
-- url     : https://prove2.me/theorems/9f32b84d-98f2-574c-ac85-17e418406a27
-- title:
--   Input model, query circuits, solvers, and the strong and weak truncation properties (Definitions 2 and 3)
-- statement:
--   **Input model.** The system register is $\mathbb C^N$ ($N\ge1$) with reference state $|0\rangle$. An instance is an invertible $A\in\mathbb C^{N\times N}$ with $\|A\|\le1$, block encoded by a unitary $O_A$ on $\mathbb C^{n_A}\otimes\mathbb C^N$ as $A=(\langle0|\otimes I)O_A(|0\rangle\otimes I)$, and a unit vector $|b\rangle=O_b|0\rangle$ with $O_b$ unitary. $x=A^{-1}|b\rangle$. $\alpha_x$ is a $\mu$-approximation of $\|x\|$ if $1/\mu\le\alpha_x/\|x\|\le\mu$ (Eq. (32)).
--
--   **Query circuits.** A query circuit on $\mathbb C^R\otimes\mathbb C^{n_A}\otimes\mathbb C^N$ is a sequence of fixed gates and oracle calls:
--   - a call of $O_A$ or $O_A^\dagger$ acts on $\mathbb C^{n_A}\otimes\mathbb C^N$, controlled on a set of basis states of the work register;
--   - a call of $O_b$ or $O_b^\dagger$ acts on $\mathbb C^N$, controlled on a set of basis states of the other registers.
--
--   A **query algorithm** with classical parameters $p$ chooses, for each $N$, $n_A$ and $p$, a work register and a query circuit with unitary fixed gates, independent of the oracles. Its queries to $O_A$ (resp. $O_b$) are its calls of $O_A,O_A^\dagger$ (resp. $O_b,O_b^\dagger$), the paper's $h_A,h_b$ (Eq. (33)). Its output is $(\langle0|\otimes I)U|00\rangle$ (Eq. (30)). An estimator measures all registers of $U|00\rangle$ in the computational basis and applies a classical function to the outcome. An abstract **solver** returns, for given oracles and parameters, a matrix $U$ on ancilla $\otimes$ system with a distinguished ancilla state $|0\rangle$. It **succeeds** with accuracy $\delta$ for a target if $\|(\langle0|\otimes I)U|00\rangle\|^2>1/2$ and the normalized output is within $\delta$ of the target.
--
--   **Definition 2** (strong truncation). There is $C>0$ such that for every instance:
--   - (67) for every $\kappa\ge\|A^{-1}\|$ and $\varepsilon>0$, $U(O_A,O_b,\kappa,\varepsilon)$ succeeds with accuracy $C\varepsilon$ for $|x\rangle$;
--   - (68) for every $0<\varepsilon<1$ and $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}(\varepsilon)$, $U(O_A,O_b,\alpha_{\kappa_{\mathrm{eff}}},\varepsilon)$ succeeds with accuracy $C\varepsilon$ for $\Pi_{\mathrm{right},[\alpha_{\kappa_{\mathrm{eff}}}^{-1},1]}x/\|\cdot\|$.
--
--   **Definition 3** (weak truncation). For a query algorithm $U(O_A,O_b,\kappa,\alpha_x,\varepsilon)$: for every $\mu\ge1$ there is $C>0$ such that for every instance and every $\mu$-approximation $\alpha_x$:
--   - (80) for every $\kappa\ge\|A^{-1}\|$ and $\varepsilon>0$, $U$ succeeds with accuracy $C\varepsilon$ for $|x\rangle$;
--   - (81) the same holds for every $0<\varepsilon<1$ and $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}(\varepsilon)$ with $|b\rangle\in\mathrm{Im}(\Pi_{\mathrm{left},[\alpha_{\kappa_{\mathrm{eff}}}^{-1},1]})$.
--
--   **Optimal state preparation**: for every $\mu\ge1$ there is $C_q$ such that $U(O_A,O_b,\alpha_{\kappa_{\mathrm{eff}}},\alpha_x,\varepsilon)$ makes at most $C_q\alpha_{\kappa_{\mathrm{eff}}}/\|x\|$ queries to $O_b$ whenever $\alpha_x$ is a $\mu$-approximation, $0<\varepsilon<1$ and $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}(\varepsilon)$.
--
--   **Success margin** (the premise of the corrected Theorem 3): for every $\mu\ge1$ there is $c>0$ with success probability $\ge1/2+c$ whenever (81) applies.
--
--   **Formalization Note** The block encoding is the paper's first simplified form (p. 12, used in Eq. (100)). The constants of $O(\varepsilon)$ are explicit and fixed before the instance. "Constant multiplicative approximation" is read as: for every $\mu\ge1$ a constant depending on $\mu$. An abstract solver need not be unitary, and its ancilla may depend on the oracles; this only enlarges the class of solvers in Theorem 2. Query circuits are what Definition 3 needs to count queries to $O_b$, and what Theorem 3's oracle replacement $O_b\to O_{b_{\mathrm{eff}}}$ needs.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Section 2.1 Eqs. (20)-(22) (pp. 11-12), Section 2.3 Eqs. (28)-(33) (pp. 14-15), Definition 2 (pp. 22-23), Definition 3 (pp. 26-27)

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD

set_option autoImplicit false

/-!
The input model, query circuits, quantum linear system solvers and the truncation properties
(A. M. Dalzell, J. Li, Y. Su, *Faster quantum linear system solver beyond the condition number*,
arXiv:2607.07691v2, Section 2.1, Eqs. (20)-(22), pp. 11-12; Section 2.3, Eqs. (28)-(33),
pp. 14-15; Definition 2, pp. 22-23; Definition 3, pp. 26-27).

* The system register is `Fin N` (`N ≥ 1`), with reference state `|0⟩`; the block encoding of `A`
  uses an ancilla register `Fin nA` (`nA ≥ 1`): `A = (⟨0| ⊗ I) O_A (|0⟩ ⊗ I)` with `O_A` unitary
  (Eq. (20) with the trivial isometries `G₀ = G₁ = |0⟩ ⊗ I`, the form used in Section 4,
  Eq. (100)); `|b⟩ = O_b |0⟩` with `O_b` unitary on the system (Eq. (22)).
* A **query circuit** acts on `R × α × ι` (work register `R`, block-encoding ancilla `α`,
  system `ι`). It is a list of steps, each either a fixed gate (independent of the oracles) or a
  call to `O_A` or `O_A†` (on `α × ι`) controlled on a set of basis states of `R`, or to `O_b`
  or `O_b†` (on `ι`) controlled on a set of basis states of `R × α` (an uncontrolled call is
  the control set `univ`). The steps are applied left to right. Queries to `O_A` count the calls
  of `O_A` and `O_A†`; queries to `O_b` those of `O_b` and `O_b†`.
* A **query algorithm** with classical parameters `p : P` chooses, for every system size `N`,
  ancilla size `nA` and parameter `p`, a work register `Fin (r + 1)` and a query circuit with
  unitary fixed gates. Its output is `(⟨0| ⊗ I) U |00⟩`, where `|0⟩` is the all-zero state of the
  ancillas `Fin (r + 1) × Fin nA` and `|00⟩` that of all registers (Eq. (30)).
-/

noncomputable section

open Matrix

namespace BeyondKappaQLS

/-! ### Input model -/

/-- The reference state `|0⟩` of a register `Fin N` (`N ≥ 1`). -/
def ket0 {N : ℕ} [NeZero N] : Fin N → ℂ :=
  Pi.single 0 1

/-- `O_A` is a (standard-form) block encoding of `A`: `O_A` is unitary and
`A = (⟨0| ⊗ I) O_A (|0⟩ ⊗ I)` (arXiv:2607.07691v2, Eqs. (20)-(21), p. 12). -/
def IsBlockEncoding {N nA : ℕ} [NeZero nA] (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  OA ∈ unitaryGroup (Fin nA × Fin N) ℂ ∧ ∀ i j, OA (0, i) (0, j) = A i j

/-- `O_b` is a unitary preparing `|b⟩ = O_b |0⟩` (arXiv:2607.07691v2, Eq. (22), p. 12). -/
def IsStatePrep {N : ℕ} [NeZero N] (Ob : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) : Prop :=
  Ob ∈ unitaryGroup (Fin N) ℂ ∧ Ob *ᵥ ket0 = b

/-- An instance of the quantum linear system problem in the standard input model
(arXiv:2607.07691v2, Sections 2.1 and 2.3): `A` is an invertible `N × N` complex matrix with
`‖A‖ ≤ 1`, block encoded by `O_A`, and `|b⟩` is a normalized state prepared by `O_b`. -/
def IsQLSInstance {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUnit A ∧ opNorm A ≤ 1 ∧ vnorm b = 1 ∧ IsBlockEncoding OA A ∧ IsStatePrep Ob b

/-- `α_x` is a `μ`-multiplicative approximation of the solution norm:
`1/μ ≤ α_x / ‖x‖ ≤ μ` (arXiv:2607.07691v2, Eq. (32), p. 14). -/
def IsNormApprox {m : Type*} [Fintype m] (μ αx : ℝ) (x : m → ℂ) : Prop :=
  1 / μ ≤ αx / vnorm x ∧ αx / vnorm x ≤ μ

/-! ### Query circuits -/

/-- One step of a query circuit on the registers `R × α × ι`. -/
inductive QStep (R α ι : Type) : Type
  /-- A fixed gate, independent of the oracles. -/
  | gate (V : Matrix (R × α × ι) (R × α × ι) ℂ)
  /-- A call to `O_A` (`adj = false`) or `O_A†` (`adj = true`) on `α × ι`, applied when the work
  register is in a basis state of `C` (controlled call). -/
  | callA (adj : Bool) (C : Finset R)
  /-- A call to `O_b` (`adj = false`) or `O_b†` (`adj = true`) on `ι`, applied when `R × α` is in
  a basis state of `C` (controlled call). -/
  | callB (adj : Bool) (C : Finset (R × α))

/-- `O` or `O†`. -/
def adjIf {m : Type*} (adj : Bool) (O : Matrix m m ℂ) : Matrix m m ℂ :=
  if adj then Oᴴ else O

variable {R α ι : Type} [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι]

/-- The matrix of one step, given the oracles `O_A` (on `α × ι`) and `O_b` (on `ι`). -/
def QStep.toMatrix (OA : Matrix (α × ι) (α × ι) ℂ) (Ob : Matrix ι ι ℂ) :
    QStep R α ι → Matrix (R × α × ι) (R × α × ι) ℂ
  | .gate V => V
  | .callA adj C => Matrix.of fun p q =>
      if p.1 = q.1 then
        (if p.1 ∈ C then adjIf adj OA p.2 q.2 else (1 : Matrix (α × ι) (α × ι) ℂ) p.2 q.2)
      else 0
  | .callB adj C => Matrix.of fun p q =>
      if p.1 = q.1 ∧ p.2.1 = q.2.1 then
        (if (p.1, p.2.1) ∈ C then adjIf adj Ob p.2.2 q.2.2 else (1 : Matrix ι ι ℂ) p.2.2 q.2.2)
      else 0

/-- The unitary implemented by a query circuit (steps applied left to right). -/
def evalSteps (steps : List (QStep R α ι)) (OA : Matrix (α × ι) (α × ι) ℂ)
    (Ob : Matrix ι ι ℂ) : Matrix (R × α × ι) (R × α × ι) ℂ :=
  steps.foldl (fun M s => s.toMatrix OA Ob * M) 1

/-- Whether a step is a query to `O_A` (a call of `O_A` or `O_A†`). -/
def QStep.isCallA : QStep R α ι → Bool
  | .callA _ _ => true
  | _ => false

/-- Whether a step is a query to `O_b` (a call of `O_b` or `O_b†`). -/
def QStep.isCallB : QStep R α ι → Bool
  | .callB _ _ => true
  | _ => false

/-- A query algorithm with classical parameters in `P` (arXiv:2607.07691v2, Section 2.3, Eq. (33)):
for every system size `N`, block-encoding ancilla size `nA` and parameter `p`, a work register
`Fin (work N nA p + 1)` and a query circuit whose fixed gates are unitary. The circuit may depend on
`N`, `nA` and `p`, never on the oracles. -/
structure QueryAlg (P : Type) : Type where
  /-- Size (minus one) of the work register. -/
  work : ℕ → ℕ → P → ℕ
  /-- The query circuit. -/
  steps : (N nA : ℕ) → (p : P) → List (QStep (Fin (work N nA p + 1)) (Fin nA) (Fin N))
  /-- The fixed gates are unitary. -/
  gate_unitary : ∀ (N nA : ℕ) (p : P), ∀ s ∈ steps N nA p, ∀ V, s = QStep.gate V →
    V ∈ unitaryGroup (Fin (work N nA p + 1) × Fin nA × Fin N) ℂ

namespace QueryAlg

variable {P : Type}

/-- The unitary `U(O_A, O_b, p)` of the algorithm on the given oracles. -/
def run (U : QueryAlg P) (N nA : ℕ) (p : P)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (U.work N nA p + 1) × Fin nA × Fin N) (Fin (U.work N nA p + 1) × Fin nA × Fin N) ℂ :=
  evalSteps (U.steps N nA p) OA Ob

/-- Number of queries to `O_A` (calls of `O_A` or `O_A†`), the paper's `h_A` (Eq. (33)). -/
def queriesA (U : QueryAlg P) (N nA : ℕ) (p : P) : ℕ :=
  (U.steps N nA p).countP QStep.isCallA

/-- Number of queries to `O_b` (calls of `O_b` or `O_b†`), the paper's `h_b` (Eq. (33)). -/
def queriesB (U : QueryAlg P) (N nA : ℕ) (p : P) : ℕ :=
  (U.steps N nA p).countP QStep.isCallB

/-- The (unnormalized) output `(⟨0| ⊗ I) U |00⟩` on the system register (Eq. (30)). -/
def output (U : QueryAlg P) (N nA : ℕ) [NeZero N] [NeZero nA] (p : P)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ) :
    Fin N → ℂ :=
  fun i => U.run N nA p OA Ob (0, 0, i) (0, 0, 0)

/-- Probability that measuring all registers of `U |00⟩` in the computational basis yields an
outcome satisfying `E`. -/
def outcomeProb (U : QueryAlg P) (N nA : ℕ) [NeZero N] [NeZero nA] (p : P)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin (U.work N nA p + 1) × Fin nA × Fin N → Prop) : ℝ :=
  open Classical in
  ∑ o ∈ Finset.univ.filter E, ‖U.run N nA p OA Ob o (0, 0, 0)‖ ^ 2

end QueryAlg

/-- A query algorithm followed by a measurement of all registers in the computational basis and
a classical estimate `est` computed from the outcome (used for the solution norm estimator of
Section 4.5). -/
structure QueryEstimator (P : Type) extends QueryAlg P where
  /-- The estimate computed from the measurement outcome. -/
  est : (N nA : ℕ) → (p : P) → Fin (work N nA p + 1) × Fin nA × Fin N → ℝ

/-! ### Solvers and the truncation properties -/

/-- One run of an abstract solver on a system of size `N`: a matrix `U` acting on
`ancilla ⊗ system` with a distinguished ancilla basis state `|0⟩` (arXiv:2607.07691v2,
Section 2.3, p. 14). -/
structure SolverRun (N : ℕ) : Type 1 where
  /-- The ancilla register. -/
  Anc : Type
  [fin : Fintype Anc]
  [dec : DecidableEq Anc]
  /-- The ancilla state `|0⟩`. -/
  zero : Anc
  /-- The solver's operator on `ancilla ⊗ system`. -/
  U : Matrix (Anc × Fin N) (Anc × Fin N) ℂ

attribute [instance] SolverRun.fin SolverRun.dec

/-- The output `(⟨0| ⊗ I) U |00⟩` of a solver run (Eq. (30)). -/
def SolverRun.output {N : ℕ} [NeZero N] (r : SolverRun N) : Fin N → ℂ :=
  fun i => r.U (r.zero, i) (r.zero, 0)

/-- An abstract quantum linear system solver `U(O_A, O_b, p)` with classical parameters `p : P`
(for Definition 2, `p = (κ, ε)`) (arXiv:2607.07691v2, Section 2.3 and Eq. (66)). -/
def Solver (P : Type) : Type 1 :=
  (N nA : ℕ) → [NeZero N] → [NeZero nA] → Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ →
    Matrix (Fin N) (Fin N) ℂ → P → SolverRun N

/-- The solver behaviour of Eq. (30): success probability `‖v‖² > 1/2` and normalized output
within `δ` of `target`. -/
def Succeeds {N : ℕ} (v target : Fin N → ℂ) (δ : ℝ) : Prop :=
  1 / 2 < vnorm v ^ 2 ∧ vnorm (normalize v - target) ≤ δ

/-- **Definition 2** (strong truncation property, arXiv:2607.07691v2, pp. 22-23). There is a
constant `C > 0` (the constant of `O(ε)`) such that for every instance:
(67) for every `κ ≥ ‖A⁻¹‖` and `ε > 0`, `U(O_A, O_b, κ, ε)` succeeds with probability `> 1/2`
and outputs `|x⟩` to accuracy `Cε`; and (68) for every `0 < ε < 1` and every
`α_κeff ≥ κ_eff(ε)`, `U(O_A, O_b, α_κeff, ε)` succeeds with probability `> 1/2` and outputs
`Π_right,[α_κeff⁻¹,1] x / ‖Π_right,[α_κeff⁻¹,1] x‖` to accuracy `Cε`. -/
def HasStrongTruncation (U : Solver (ℝ × ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ), IsQLSInstance A b OA Ob →
    (∀ κ ε : ℝ, opNorm A⁻¹ ≤ κ → 0 < ε →
      Succeeds (U N nA OA Ob (κ, ε)).output (normalize (solution A b)) (C * ε)) ∧
    (∀ α ε : ℝ, 0 < ε → ε < 1 → effCond A b ε ≤ α →
      Succeeds (U N nA OA Ob (α, ε)).output
        (normalize (svProjRight A (Set.Icc α⁻¹ 1) *ᵥ solution A b)) (C * ε))

/-- **Definition 3** (weak truncation property, arXiv:2607.07691v2, p. 26), for a query algorithm
`U(O_A, O_b, κ, α_x, ε)` with parameters `(κ, α_x, ε)`. "`α_x` is a constant multiplicative
approximation of `‖x‖`" is read as: for every `μ ≥ 1` there is a constant `C = C(μ) > 0` that
works for every `μ`-approximation `α_x`. Then: (80) for every `κ ≥ ‖A⁻¹‖` and `ε > 0` the solver
succeeds with probability `> 1/2` and outputs `|x⟩` to accuracy `Cε`; (81) for every `0 < ε < 1`,
every `α_κeff ≥ κ_eff(ε)` and every `|b⟩ ∈ Im(Π_left,[α_κeff⁻¹,1])`,
`U(O_A, O_b, α_κeff, α_x, ε)` succeeds with probability `> 1/2` and outputs `|x⟩` to accuracy
`Cε`. -/
def HasWeakTruncation (U : QueryAlg (ℝ × ℝ × ℝ)) : Prop :=
  ∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ, 0 < C ∧ ∀ (N nA : ℕ) [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
    IsQLSInstance A b OA Ob → ∀ αx : ℝ, IsNormApprox μ αx (solution A b) →
    (∀ κ ε : ℝ, opNorm A⁻¹ ≤ κ → 0 < ε →
      Succeeds (U.output N nA (κ, αx, ε) OA Ob) (normalize (solution A b)) (C * ε)) ∧
    (∀ α ε : ℝ, 0 < ε → ε < 1 → effCond A b ε ≤ α →
      svProjLeft A (Set.Icc α⁻¹ 1) *ᵥ b = b →
      Succeeds (U.output N nA (α, αx, ε) OA Ob) (normalize (solution A b)) (C * ε))

/-- **Optimal query complexity of initial state preparation** (arXiv:2607.07691v2, Definition 3,
p. 27): `U(O_A, O_b, α_κeff, α_x, ε)` makes `O(α_κeff / ‖x‖)` queries to `O_b`, i.e. for every
`μ ≥ 1` there is `C_q > 0` with at most `C_q · α_κeff / ‖x‖` calls of `O_b`, `O_b†` whenever
`α_x` is a `μ`-approximation of `‖x‖`, `0 < ε < 1` and `α_κeff ≥ κ_eff(ε)`. -/
def HasOptimalStatePrep (U : QueryAlg (ℝ × ℝ × ℝ)) : Prop :=
  ∀ μ : ℝ, 1 ≤ μ → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (N nA : ℕ) [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
    IsQLSInstance A b OA Ob → ∀ αx : ℝ, IsNormApprox μ αx (solution A b) →
    ∀ α ε : ℝ, 0 < ε → ε < 1 → effCond A b ε ≤ α →
      (U.queriesB N nA (α, αx, ε) : ℝ) ≤ Cq * α / vnorm (solution A b)

/-- Success-probability margin in the truncated regime of Definition 3 (the premise added in the
corrected Theorem 3): for every `μ ≥ 1` there is a constant `c > 0` such that, whenever (81)
applies, the success probability is at least `1/2 + c`. -/
def HasSuccessMargin (U : QueryAlg (ℝ × ℝ × ℝ)) : Prop :=
  ∀ μ : ℝ, 1 ≤ μ → ∃ c : ℝ, 0 < c ∧ ∀ (N nA : ℕ) [NeZero N] [NeZero nA]
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
    IsQLSInstance A b OA Ob → ∀ αx : ℝ, IsNormApprox μ αx (solution A b) →
    ∀ α ε : ℝ, 0 < ε → ε < 1 → effCond A b ε ≤ α →
      svProjLeft A (Set.Icc α⁻¹ 1) *ᵥ b = b →
      1 / 2 + c ≤ vnorm (U.output N nA (α, αx, ε) OA Ob) ^ 2

end BeyondKappaQLS


