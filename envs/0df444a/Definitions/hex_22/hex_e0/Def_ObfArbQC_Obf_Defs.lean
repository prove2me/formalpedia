-- Prove2me | Definitions.hex_22.hex_e0.Def_ObfArbQC_Obf_Defs
-- name    : ObfArbQC_Obf_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:13.679304+00:00
-- url     : https://prove2.me/theorems/22e08cc5-4924-5189-ab81-5826d9f7a6af
-- title:
--   Quantum obfuscation in the classical oracle model, iO and ideal obfuscation (Definitions 4.3-4.5), the ideal functionality of Figure 1
-- statement:
--   1. **Definition 4.3.** A quantum obfuscation scheme for a class $\mathcal Q$ in the classical oracle model is a pair of QPT algorithms: $\mathsf{QObf}(1^\lambda,Q)\to(\tilde\psi,F)$ outputs an auxiliary state $\tilde\psi$ and a classical function $F$ (given by a classical description, evaluated by an efficient algorithm), and $\mathsf{QEval}^F(\rho_{\mathrm{in}},\tilde\psi)\to(\rho_{\mathrm{out}},\tilde\psi')$ makes quantum queries to $F$. It is **functionality-preserving**, $\mathbb E_{(\tilde\psi,F)}\|\mathsf{QEval}^F(\cdot,\tilde\psi)-Q(\cdot)\|_\diamond=\mathsf{negl}(\lambda)$, and **functionality-preserving with reusability**, $\mathbb E_{(\tilde\psi,F)}\|\mathsf{QEval}^F(\cdot,\tilde\psi)-(Q(\cdot),\tilde\psi)\|_\diamond=\mathsf{negl}(\lambda)$.
--   2. **Definition 4.4.** **Indistinguishability obfuscation**: for every QPT adversary and $Q,Q'\in\mathcal Q$ with the same parameter and $\|Q(\cdot)-Q'(\cdot)\|_\diamond\le\mathsf{negl}(\lambda)$, $\Pr[1\leftarrow\mathcal A^F(\tilde\psi)]$ differs by $\mathsf{negl}(\lambda)$ between obfuscations of $Q$ and $Q'$.
--   3. **Definition 4.5.** **Ideal obfuscation** under a family of ideal functionalities $\{\mathsf{Ideal}_{\lambda,p,\Phi}\}$ (interactive quantum machines): (simulation security) one stateful QPT simulator $\mathsf{Sim}$ such that for every QPT adversary and every $Q\in\mathcal Q$ with parameter $p$ implementing $\Phi$ up to negligible diamond error,
--   $$\Big|\Pr_{(\tilde\psi,F)\leftarrow\mathsf{QObf}(1^\lambda,Q)}\big[1\leftarrow\mathcal A^F(\tilde\psi)\big]-\Pr_{(\tilde\psi,F_{\mathsf{Sim}})\leftarrow\mathsf{Sim}^{\mathsf{Ideal}_{\lambda,p,\Phi}}}\big[1\leftarrow\mathcal A^{F^{\mathsf{Ideal}_{\lambda,p,\Phi}}_{\mathsf{Sim}}}(\tilde\psi)\big]\Big|=\mathsf{negl}(\lambda);$$
--   (faithfulness) a QPT algorithm that, given $1^\lambda$ and any $Q\in\mathcal Q$ with parameter $p$ computing $\Phi$ up to negligible error, implements $\mathsf{Ideal}_{\lambda,p,\Phi}$ with negligible statistical error.
--   4. **Figure 1.** $\mathsf{Ideal}_{\lambda,p,\Phi}$: on initialization with $p=(n,n',m,s)$ it samples $W\leftarrow\mu^{\mathsf{unif}}_\Phi(2^{\lambda+m})$ and outputs $(1^\lambda,1^p)$; on query $(b\in\{\pm1\},\rho\in\mathcal D_{\lambda+m})$ it applies $W^b$ to $\rho$.
--   5. **Theorem 4.6** ([HT25]) uses the ideal functionality giving black-box access to $U$ and $U^\dagger$ for a unitary map $\Phi=U(\cdot)U^\dagger$.
--
--   **Formalization Note** An interactive machine is a random parameter, a memory register and, for each query direction, a superoperator on query register $\otimes$ memory. The simulator is generated from $(1^\lambda,1^p)$ (the output of $\mathsf{Ideal}$ at initialization); its answers to the adversary's oracle queries run on the query register and its own memory, with forward and inverse access to the functionality. $\mathsf{QEval}$ is generated from the public $(1^\lambda,1^p)$. "Implements with negligible statistical error" is read as: every distinguisher making polynomially many forward and inverse queries has negligible advantage. Adversaries are non-uniform polynomial-size circuits. The $\lambda+m$ qubits of Figure 1 are written $(\lambda+m-n')+n'$.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Definitions 4.3-4.5, pp. 26-27; Theorem 4.6, p. 28; Figure 1, p. 32 (PDF 26-28, 32)

import Mathlib
import Definitions.hex_4a.hex_81.Def_ObfArbQC_Prelim_Query
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity MeasureTheory

/-! # Quantum obfuscation in the classical oracle model (Sections 4.1, 4.2)

Huang, Tang, arXiv:2601.08969v2, Definitions 4.3, 4.4, 4.5 (pp. 26-27), Theorem 4.6 (p. 28),
Figure 1 (p. 32).

**Syntax.** `QObf(1^λ, Q)` is a uniform QPT algorithm (no oracle) whose output register holds the
auxiliary state `ψ̃` (`a` qubits) and the description `δ` (`c` bits, measured in the computational
basis) of the classical function `F = F_δ`, evaluated by the scheme's polynomial-time algorithm `ev`
and queried quantumly as `|x, y⟩ ↦ |x, y ⊕ F(x)⟩`. `QEval^F(ρ_in, ψ̃)` is a uniform QPT algorithm
with quantum queries to `F` that outputs `ρ_out` (`n'` qubits) followed by the recovered auxiliary
state `ψ̃'` (`a` qubits). All lengths are functions of `(λ, p)`. `QEval` is generated from the public
`(1^λ, 1^p)`.

**Interactive machines.** An ideal functionality is a random stateful machine: a random parameter
`θ` (e.g. `W ∼ μ^unif_Φ`), a memory of `s` qubits, and for each query direction `b` a superoperator on
query register ⊗ memory. A simulator gets `(1^λ, 1^p)` (the initialization output of the
functionality of Figure 1) and black-box access to the functionality; its responses to the
adversary's oracle queries (`F_Sim`) run with the simulator's own memory. -/

/-- `ρ` on `a` qubits relabeled as `b = a` qubits. -/
def reBits {a b : ℕ} (h : a = b) (ρ : QOp a) : QOp b :=
  fun z z' => ρ (z ∘ Fin.cast h) (z' ∘ Fin.cast h)

/-- A superoperator on `a` qubits relabeled as one on `b = a` qubits. -/
def reSup {a b : ℕ} (h : a = b) (Λ : Superop (Bits a) (Bits a)) : Superop (Bits b) (Bits b) :=
  fun X => reBits h (Λ (reBits h.symm X))

/-- The partial trace over the last `a` qubits. -/
def ptrRight {b a : ℕ} (σ : QOp (b + a)) : QOp b :=
  fun v v' => ∑ u : Bits a, σ (Fin.append v u) (Fin.append v' u)

/-- The (unnormalized) state of the first `a` qubits when the last `c` qubits are measured with
outcome `δ`. -/
def condAux {a c : ℕ} (ω : QOp (a + c)) (δ : Bits c) : QOp a :=
  fun u u' => ω (Fin.append u δ) (Fin.append u' δ)

/-- `Pr[first qubit = 1]` (the adversary's output bit) on a register `1 + M`. -/
def probFirst {M : ℕ} (σ : QOp (1 + M)) : ℝ :=
  ∑ z : Bits (1 + M), if z ⟨0, by omega⟩ = true then (σ z z).re else 0

/-- A quantum obfuscation scheme `(QObf, QEval)` in the classical oracle model (syntax of
Definition 4.3, p. 26). -/
structure Scheme where
  /-- length of the auxiliary state `ψ̃` -/
  a : ℕ → Param → ℕ
  /-- length of the description of `F` -/
  c : ℕ → Param → ℕ
  /-- input length of `F` -/
  fi : ℕ → Param → ℕ
  /-- output length of `F` -/
  fo : ℕ → Param → ℕ
  /-- `QObf(1^λ, Q)` for a circuit `Q` with parameter `p` -/
  obf : (lam : ℕ) → (p : Param) → PCirc → Prog 0 noPorts 0 (a lam p + c lam p)
  /-- the evaluation algorithm of the classical functions `F_δ` -/
  ev : Str → Str
  /-- `QEval^F(ρ_in, ψ̃) → (ρ_out, ψ̃')` -/
  eval : (lam : ℕ) → (p : Param) →
    Prog 1 (fun _ => fi lam p + fo lam p) (p.n + a lam p) (p.n' + a lam p)

namespace Scheme

/-- The classical function `F_δ : {0,1}^{fi} → {0,1}^{fo}` with description `δ`. -/
def Fd (S : Scheme) (lam : ℕ) (p : Param) (δ : Bits (S.c lam p)) :
    Bits (S.fi lam p) → Bits (S.fo lam p) :=
  fun x => ofStr _ (S.ev (pairS (toStr δ) (toStr x)))

/-- The output of `QObf(1^λ, Q)` (auxiliary state and description register). -/
def obfOut (S : Scheme) (lam : ℕ) (p : Param) (Q : PCirc) : QOp (S.a lam p + S.c lam p) :=
  (S.obf lam p Q).chan (noOracle 0) 1

/-- `QEval^{F_δ}`: input ⊗ auxiliary state ↦ output ⊗ recovered auxiliary state. -/
def evalChan (S : Scheme) (lam : ℕ) (p : Param) (δ : Bits (S.c lam p)) :
    Superop (Bits (p.n + S.a lam p)) (Bits (p.n' + S.a lam p)) :=
  (S.eval lam p).chan (fun _ => fPort (S.Fd lam p δ))

/-- The probability `Pr[δ]` of the description `δ`. -/
def wt (S : Scheme) (lam : ℕ) (p : Param) (Q : PCirc) (δ : Bits (S.c lam p)) : ℝ :=
  (condAux (S.obfOut lam p Q) δ).trace.re

/-- The auxiliary state `ψ̃` given the description `δ` (normalized). -/
def aux (S : Scheme) (lam : ℕ) (p : Param) (Q : PCirc) (δ : Bits (S.c lam p)) : QOp (S.a lam p) :=
  ((S.wt lam p Q δ : ℂ)⁻¹) • condAux (S.obfOut lam p Q) δ

/-- `QObf` and `QEval` are QPT algorithms (Definition 4.3), and `F` is efficiently computable. -/
def IsQPT (S : Scheme) : Prop :=
  UniformQPT (k := 0) (ar := fun _ => noPorts) (i := fun _ => 0)
      (o := fun x : ℕ × PCirc => S.a x.1 x.2.param + S.c x.1 x.2.param)
      (fun x : ℕ × PCirc => pairS (unary x.1) x.2.enc) (fun x => S.obf x.1 x.2.param x.2) ∧
    UniformQPT (k := 1) (ar := fun x : ℕ × Param => fun _ => S.fi x.1 x.2 + S.fo x.1 x.2)
      (i := fun x => x.2.n + S.a x.1 x.2) (o := fun x => x.2.n' + S.a x.1 x.2)
      (fun x : ℕ × Param => paramStr x.1 x.2) (fun x => S.eval x.1 x.2) ∧
    PolyTimeComputable S.ev

/-- `Pr_{(ψ̃,F) ← QObf(1^λ, Q)}[1 ← A^F(ψ̃)]`. -/
def realProb (S : Scheme) (lam : ℕ) (p : Param) (Q : PCirc)
    (A : Prog 1 (fun _ => S.fi lam p + S.fo lam p) (S.a lam p) 1) : ℝ :=
  ∑ δ : Bits (S.c lam p),
    probOne (A.chan (fun _ => fPort (S.Fd lam p δ)) (condAux (S.obfOut lam p Q) δ))

end Scheme

/-- **Functionality preservation** (Definition 4.3, p. 26): for every `Q` in the class,
`E_{(ψ̃,F) ← QObf(1^λ,Q)} ‖QEval^F(·, ψ̃) − Q(·)‖_⋄ = negl(λ)` (the output register of `QEval`). -/
def FuncPres (S : Scheme) (Cls : (ℕ → PCirc) → Prop) : Prop :=
  ∀ Q, Cls Q → ∃ ν, Negligible ν ∧ ∀ lam,
    ∑ δ : Bits (S.c lam (Q lam).param), S.wt lam (Q lam).param (Q lam) δ *
      diamondDist
        (fun ρ => ptrRight (S.evalChan lam (Q lam).param δ
          (kronBits ρ (S.aux lam (Q lam).param (Q lam) δ))))
        (Q lam).Γ ≤ ν lam

/-- **Functionality preservation with reusability** (Definition 4.3, p. 26):
`E_{(ψ̃,F) ← QObf(1^λ,Q)} ‖QEval^F(·, ψ̃) − (Q(·), ψ̃)‖_⋄ = negl(λ)`, comparing the output together
with the recovered auxiliary state with `Q(ρ) ⊗ ψ̃`. -/
def FuncPresReuse (S : Scheme) (Cls : (ℕ → PCirc) → Prop) : Prop :=
  ∀ Q, Cls Q → ∃ ν, Negligible ν ∧ ∀ lam,
    ∑ δ : Bits (S.c lam (Q lam).param), S.wt lam (Q lam).param (Q lam) δ *
      diamondDist
        (fun ρ => S.evalChan lam (Q lam).param δ (kronBits ρ (S.aux lam (Q lam).param (Q lam) δ)))
        (fun ρ => kronBits ((Q lam).Γ ρ) (S.aux lam (Q lam).param (Q lam) δ)) ≤ ν lam

/-- **Definition 4.3** (p. 26): a quantum obfuscation scheme for the class `Cls` in the classical
oracle model: QPT, functionality-preserving, and functionality-preserving with reusability. -/
def IsQObfScheme (S : Scheme) (Cls : (ℕ → PCirc) → Prop) : Prop :=
  S.IsQPT ∧ FuncPres S Cls ∧ FuncPresReuse S Cls

/-- **Definition 4.4** (p. 26): (robust) **indistinguishability obfuscation**: for every
polynomial-size adversary and all `Q, Q'` in the class with the same parameter and
`‖Q(·) − Q'(·)‖_⋄ ≤ negl(λ)`, the acceptance probabilities on their obfuscations differ by a negligible
function. -/
def IsIO (S : Scheme) (Cls : (ℕ → PCirc) → Prop) : Prop :=
  ∀ Q Q' : ℕ → PCirc, Cls Q → Cls Q' → (∀ lam, (Q' lam).param = (Q lam).param) →
    (∃ ν, Negligible ν ∧ ∀ lam, diamondDist (Q lam).Γ (castSup (Q' lam).Γ) ≤ ν lam) →
    ∀ A : (lam : ℕ) → Prog 1 (fun _ => S.fi lam (Q lam).param + S.fo lam (Q lam).param)
        (S.a lam (Q lam).param) 1,
      PolySize (k := 1) (ar := fun lam _ => S.fi lam (Q lam).param + S.fo lam (Q lam).param)
        (i := fun lam => S.a lam (Q lam).param) (o := fun _ => 1) A →
      ∃ ν, Negligible ν ∧ ∀ lam,
        |S.realProb lam (Q lam).param (Q lam) (A lam) -
          S.realProb lam (Q lam).param (Q' lam) (A lam)| ≤ ν lam

/-! ## Ideal functionalities -/

/-- An **interactive quantum machine** with query register of `qa` qubits: a random parameter
`θ ∼ law`, a memory of `s` qubits with initial state `σ₀ θ`, and for each direction `b` (`false`:
`b = +1`, `true`: `b = −1`) a superoperator on query register ⊗ memory. -/
structure IMachine (qa : ℕ) where
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  law : Measure Θ
  s : ℕ
  σ₀ : Θ → QOp s
  R : Θ → Bool → Superop (Bits (qa + s)) (Bits (qa + s))

attribute [instance] IMachine.mΘ

/-- A family of ideal functionalities `{Ideal_{λ,p,Φ}}` (Definition 4.5): the query size depends on
`(λ, p)`. -/
structure IdealFamily where
  qa : ℕ → Param → ℕ
  M : (lam : ℕ) → (p : Param) → Superop (Bits p.n) (Bits p.n') → IMachine (qa lam p)

/-- A stateful simulator: memory size, the initialization program (outputs `ψ̃` and the memory) and
the response program (`F_Sim`, on the adversary's query register ⊗ memory), each with black-box
access to the ideal functionality (one port of size `qa`, forward and inverse queries). -/
structure Simulator (S : Scheme) (I : IdealFamily) where
  s : ℕ → Param → ℕ
  init : (lam : ℕ) → (p : Param) → Prog 1 (fun _ => I.qa lam p) 0 (S.a lam p + s lam p)
  resp : (lam : ℕ) → (p : Param) →
    Prog 1 (fun _ => I.qa lam p) (S.fi lam p + S.fo lam p + s lam p)
      (S.fi lam p + S.fo lam p + s lam p)

/-- The simulator is QPT: both programs are generated from `(1^λ, 1^p)` in polynomial time. -/
def Simulator.IsQPT {S : Scheme} {I : IdealFamily} (Sim : Simulator S I) : Prop :=
  UniformQPT (k := 1) (ar := fun x : ℕ × Param => fun _ => I.qa x.1 x.2) (i := fun _ => 0)
      (o := fun x => S.a x.1 x.2 + Sim.s x.1 x.2)
      (fun x : ℕ × Param => paramStr x.1 x.2) (fun x => Sim.init x.1 x.2) ∧
    UniformQPT (k := 1) (ar := fun x : ℕ × Param => fun _ => I.qa x.1 x.2)
      (i := fun x => S.fi x.1 x.2 + S.fo x.1 x.2 + Sim.s x.1 x.2)
      (o := fun x => S.fi x.1 x.2 + S.fo x.1 x.2 + Sim.s x.1 x.2)
      (fun x : ℕ × Param => paramStr x.1 x.2) (fun x => Sim.resp x.1 x.2)

/-- `Pr_{(ψ̃, F_Sim) ← Sim^{Ideal_{λ,p,Φ}}}[1 ← A^{F_Sim^{Ideal_{λ,p,Φ}}}(ψ̃)]`: draw `θ`; run the
simulator's initialization with access to the functionality (functionality memory initialized to
`σ₀ θ`); give `ψ̃` to the adversary; answer each of the adversary's oracle queries with the response
program on query register ⊗ simulator memory, with access to the functionality. -/
def idealProb (S : Scheme) (I : IdealFamily) (Sim : Simulator S I) (lam : ℕ) (p : Param)
    (Φ : Superop (Bits p.n) (Bits p.n'))
    (A : Prog 1 (fun _ => S.fi lam p + S.fo lam p) (S.a lam p) 1) : ℝ :=
  ∫ θ, (probFirst (A.chanJ (Sim.s lam p + (I.M lam p Φ).s)
      (fun _ _ => reSup (Nat.add_assoc _ _ _)
        ((Sim.resp lam p).chanJ (I.M lam p Φ).s (fun _ => (I.M lam p Φ).R θ)))
      (reBits (Nat.add_assoc _ _ _)
        ((Sim.init lam p).chanJ (I.M lam p Φ).s (fun _ => (I.M lam p Φ).R θ)
          (reBits (Nat.zero_add _).symm ((I.M lam p Φ).σ₀ θ)))))) ∂(I.M lam p Φ).law

/-- **Simulation security** (Definition 4.5, p. 27), robust version: there is one stateful QPT
simulator such that for every circuit family `Q` in the class, every family `Φ` of target maps that
`Q` implements up to negligible diamond error, and every polynomial-size adversary `A`, the real and
ideal acceptance probabilities differ by a negligible function. -/
def SimSecure (S : Scheme) (I : IdealFamily) (Cls : (ℕ → PCirc) → Prop)
    (Target : (n n' : ℕ) → Superop (Bits n) (Bits n') → Prop) : Prop :=
  ∃ Sim : Simulator S I, Sim.IsQPT ∧
    ∀ Q, Cls Q → ∀ Φ : (lam : ℕ) → Superop (Bits (Q lam).n) (Bits (Q lam).n'),
      (∀ lam, Target _ _ (Φ lam)) → ImplNegl Q Φ →
      ∀ A : (lam : ℕ) → Prog 1 (fun _ => S.fi lam (Q lam).param + S.fo lam (Q lam).param)
          (S.a lam (Q lam).param) 1,
        PolySize (k := 1) (ar := fun lam _ => S.fi lam (Q lam).param + S.fo lam (Q lam).param)
          (i := fun lam => S.a lam (Q lam).param) (o := fun _ => 1) A →
        ∃ ν, Negligible ν ∧ ∀ lam,
          |S.realProb lam (Q lam).param (Q lam) (A lam) -
            idealProb S I Sim lam (Q lam).param (Φ lam) (A lam)| ≤ ν lam

/-- A stateful machine built from `(1^λ, Q)` and a query budget `1^T`: memory size, initialization
and the responses to forward (`false`) and inverse (`true`) queries.

**Formalization Note** An interactive QPT machine may let its memory grow with the interaction (the
relation registers `L, R, L', R'` of Algorithm 1 hold one pair per query answered, p. 36). With a
fixed memory register this is modelled by a family indexed by an upper bound `T` on the number of
queries the machine will answer: its memory is allocated for `T` queries, and it is generated in time
polynomial in `λ`, `|Q|` and `T`. A machine whose memory is fixed before the number of queries is
known could not answer more queries than its memory records, so the budget is necessary. -/
structure StatefulImpl (I : IdealFamily) where
  s : ℕ → PCirc → ℕ → ℕ
  init : (lam : ℕ) → (Q : PCirc) → (T : ℕ) → Prog 0 noPorts 0 (s lam Q T)
  resp : (lam : ℕ) → (Q : PCirc) → (T : ℕ) → Bool →
    Prog 0 noPorts (I.qa lam Q.param + s lam Q T) (I.qa lam Q.param + s lam Q T)

/-- The implementation is QPT: generated in polynomial time from `(1^λ, Q, 1^T)`. -/
def StatefulImpl.IsQPT {I : IdealFamily} (Alg : StatefulImpl I) : Prop :=
  UniformQPT (k := 0) (ar := fun _ => noPorts) (i := fun _ => 0)
      (o := fun x : ℕ × PCirc × ℕ => Alg.s x.1 x.2.1 x.2.2)
      (fun x : ℕ × PCirc × ℕ => pairS (unary x.1) (pairS x.2.1.enc (unary x.2.2)))
      (fun x => Alg.init x.1 x.2.1 x.2.2) ∧
    UniformQPT (k := 0) (ar := fun _ => noPorts)
      (i := fun x : ℕ × PCirc × ℕ × Bool => I.qa x.1 x.2.1.param + Alg.s x.1 x.2.1 x.2.2.1)
      (o := fun x => I.qa x.1 x.2.1.param + Alg.s x.1 x.2.1 x.2.2.1)
      (fun x : ℕ × PCirc × ℕ × Bool =>
        pairS (unary x.1) (pairS x.2.1.enc (pairS (unary x.2.2.1) [x.2.2.2])))
      (fun x => Alg.resp x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- A superoperator on `a + s` qubits as one on the product register `{0,1}^a × {0,1}^s`. -/
def toProdSup {a s : ℕ} (R : Superop (Bits (a + s)) (Bits (a + s))) :
    Superop (Bits a × Bits s) (Bits a × Bits s) :=
  fun X => Matrix.reindex (splitBits a s) (splitBits a s)
    (R (Matrix.reindex (splitBits a s).symm (splitBits a s).symm X))

/-- **Faithfulness** (Definition 4.5, p. 27): a QPT algorithm that, given `1^λ` and any circuit in the
class with parameter `p` computing `Φ` up to negligible diamond error, implements `Ideal_{λ,p,Φ}` with
negligible statistical error: every distinguisher making polynomially many queries `t(λ)` (forward
and inverse, in any order) to it, run with query budget `T = t(λ)`, versus to `Ideal_{λ,p,Φ}`, has
negligible advantage. -/
def Faithful (I : IdealFamily) (Cls : (ℕ → PCirc) → Prop)
    (Target : (n n' : ℕ) → Superop (Bits n) (Bits n') → Prop) : Prop :=
  ∃ Alg : StatefulImpl I, Alg.IsQPT ∧
    ∀ Q, Cls Q → ∀ Φ : (lam : ℕ) → Superop (Bits (Q lam).n) (Bits (Q lam).n'),
      (∀ lam, Target _ _ (Φ lam)) → ImplNegl Q Φ →
      ∀ t : ℕ → ℕ, PolyQueries t →
      ∀ D : (lam : ℕ) → QAdv (Bits (I.qa lam (Q lam).param)) (t lam),
        ∃ ν, Negligible ν ∧ ∀ lam,
          |(D lam).accept ((Alg.init lam (Q lam) (t lam)).chan (noOracle 0) 1)
              (fun b => toProdSup ((Alg.resp lam (Q lam) (t lam) b).chan (noOracle 0))) -
            ∫ θ, (D lam).accept ((I.M lam (Q lam).param (Φ lam)).σ₀ θ)
              (fun b => toProdSup ((I.M lam (Q lam).param (Φ lam)).R θ b))
              ∂(I.M lam (Q lam).param (Φ lam)).law| ≤ ν lam

/-- **Definition 4.5** (p. 27): the scheme achieves **ideal obfuscation** for the class under the
family of ideal functionalities `I`: simulation security and faithfulness. -/
def IsIdealObf (S : Scheme) (I : IdealFamily) (Cls : (ℕ → PCirc) → Prop)
    (Target : (n n' : ℕ) → Superop (Bits n) (Bits n') → Prop) : Prop :=
  SimSecure S I Cls Target ∧ Faithful I Cls Target

/-- Target maps of Definition 4.5: arbitrary quantum maps. -/
def cptpT : (n n' : ℕ) → Superop (Bits n) (Bits n') → Prop := fun _ _ Φ => IsCPTP Φ

/-- Target maps of Theorem 4.6: unitary transformations. -/
def unitaryT : (n n' : ℕ) → Superop (Bits n) (Bits n') → Prop := fun _ _ Φ => IsUnitaryChannel Φ

/-- **Figure 1** (p. 32): the ideal functionality `Ideal_{λ,p,Φ}`. On initialization with
`p = (n, n', m, s)` it samples `W ← μ^unif_Φ(2^{λ+m})` (and outputs `(1^λ, 1^p)`); on query
`(b ∈ {±1}, ρ ∈ D_{λ+m})` it applies `W^b` (`W^{−1} = W†`) and outputs the result.

**Formalization Note** The `λ + m` qubits are written `(λ + m − n') + n'` (equal, as `n' ≤ m`), so
that `μ^unif_Φ` is typed as in `muUnif`. -/
def fig1 : IdealFamily where
  qa lam p := (lam + p.m - p.n') + p.n'
  M lam p Φ :=
    { Θ := UGrp (Bits ((lam + p.m - p.n') + p.n'))
      law := muUnif (lam + p.m - p.n') p.n p.n' Φ
      s := 0
      σ₀ := fun _ => 1
      R := fun W b => uPort (W : QOp ((lam + p.m - p.n') + p.n')) b }

/-- The ideal functionality of **Theorem 4.6** ([HT25], p. 28): black-box access to the unitary
transformation `U` (forward queries) and to `U†` (inverse queries), for a unitary map
`Φ = U(·)U†` on `n` qubits. -/
def htIdeal : IdealFamily where
  qa _ p := p.n
  M _ p Φ :=
    { Θ := Unit
      law := Measure.dirac ()
      s := 0
      σ₀ := fun _ => 1
      R := fun _ b => if b then adjSuperop (castSup (a := p.n) (b := p.n) Φ)
        else castSup (a := p.n) (b := p.n) Φ }

end ObfArbQC


