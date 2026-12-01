-- Prove2me | Definitions.hex_81.hex_87.Def_QFairEx_CompiledCircuit
-- name    : QFairEx_CompiledCircuit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:12:25.392157+00:00
-- url     : https://prove2.me/theorems/81876bbc-5b31-5044-aa00-82987457f8b0
-- title:
--   Compiled verification circuits (§6.2): instructions, semantics, and the property proved by Lemma 6.5
-- statement:
--   **The supported form of a verification circuit (Section 6.2).** "The compiler produces a circuit on the input, zero-initialized workspace, and prescribed $|P\rangle,|T\rangle$ auxiliary states. It identifies the measurements introduced by compilation, which we call the added measurements. The compiled circuit consists of two types of instructions":
--
--   - **Classically-controlled unitary** (`Instr.gate ctrl G`): a gate $G\in\{I,X,Z,H,\mathrm{CNOT}\}$ on specified wires, unconditional (`ctrl = none`) or controlled on a classical bit, which is a function of the outcomes of the added measurements made so far (Lemma 6.5: "all classical controls are functions of $B$").
--   - **Measurement** (`Instr.meas a added`): "Measure a specified wire in the computational basis, record its outcome, and remove that wire from subsequent instructions"; the flag marks the added measurements.
--
--   A **compiled circuit** for an $n$-qubit input (`CompiledCircuit n`) consists of a number `aux` of auxiliary wires with their input-independent state $\omega$, the list of instructions on the $n+\mathrm{aux}$ wires (the input wires first), the output wire order `out` (the circuit "retains $n$ quantum output qubits"), and the decision `verdict` as a function of the outcomes of the measurements that are not added ("The measurements other than the added measurements supply the original verifier's decision").
--
--   Derived notions: the initial width $w_{p,0}=n+\mathrm{aux}$; the counts $g_p$ (`numGates`), $m_p$ (`numMeas`), $r_p$ (`numAdded`); the resolved gate $G'$ and the broadcast control bit of an instruction for a given record of outcomes; the ordered list $W$ of current wire labels before an instruction (`wires`).
--
--   **Semantics.** For a record assigning an outcome to every measurement, `branchOp` is the product of the instructions' operators (resolved gates and projectors onto the recorded outcomes), and `branchOut rec X` is the resulting operator on the output wires, in output order, when the input wires carry $X$ and the auxiliary wires carry $\omega$, all other wires being traced out.
--
--   **Well-formedness** (`WellFormed`): $\omega$ is a density operator; a measured wire is not used afterwards; the wires of a CNOT are distinct; the output wires are distinct and are exactly the wires that are never measured ("Every non-output wire is measured").
--
--   **The circuit implements $\{\Pi,I-\Pi\}$** (`Implements proj`): for every value $b$ of the added outcomes and every decision $f$,
--   $$\sum_{\text{histories with added outcomes }b\text{ and decision }f}\ \mathrm{out}\big(\text{branch}(X\otimes\omega)\big)\;=\;2^{-r_p}\,\Pi_fX\Pi_f\qquad\text{for every operator }X,$$
--   with $\Pi_{acc}=\Pi$, $\Pi_{rej}=I-\Pi$. This is the identity of **Lemma 6.5** (uniform, independent added outcomes; decision and output $\Pi_{p,f}\rho\Pi_{p,f}$), stated for all operators so that it holds "jointly with any reference register". Circuits produced by the compiler of Section 6.2 satisfy it by Lemma 6.5; the security theorem is stated for any well-formed circuit with this property.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §6.2 (pp.34–36), Lemma 6.5 (p.35); Protocol 6.9 step 2 (pp.41–42); Protocol 6.10 (p.42)

import Mathlib
import Definitions.hex_dc.hex_2a.Def_QFairEx_Code

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)
open scoped ComplexOrder

/-!
# Compiled verification circuits (§6.2)

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §6.2 (pp.34–36): the supported form of a verification circuit and
Lemma 6.5.
-/

/-- **An instruction of a compiled circuit** on wire labels `Fin w` (§6.2, p.34).

* `gate ctrl G`: "Apply a gate from `{I, X, Z, H, CNOT}` to specified wires, controlled on a
  classical bit." The control is `none` for an unconditional gate; `some f` is the classical bit
  `f B`, where `B` is the list of the outcomes of the added measurements made so far, in order
  (Lemma 6.5: "all classical controls are functions of `B`").
* `meas a added`: "Measure a specified wire in the computational basis, record its outcome, and
  remove that wire from subsequent instructions." `added` marks the measurements introduced by
  compilation ("the added measurements"). -/
inductive Instr (w : ℕ) : Type
  | gate (ctrl : Option (List Bool → Bool)) (G : LGate (Fin w)) : Instr w
  | meas (a : Fin w) (added : Bool) : Instr w

/-- **A compiled verification circuit** for an `n`-qubit input (§6.2): it acts on the `n` input
wires followed by `aux` auxiliary wires prepared in the input-independent state `ω` ("the input,
zero-initialized workspace, and prescribed `|P⟩`, `|T⟩` auxiliary states").

* `instrs`: the instructions, in order.
* `out`: the output wire order (the circuit "retains `n` quantum output qubits").
* `verdict`: the verifier's decision (`true` is `acc`) as a function of the outcomes, in order, of
  the measurements that are not added ("The measurements other than the added measurements supply
  the original verifier's decision"). -/
structure CompiledCircuit (n : ℕ) where
  aux : ℕ
  ω : Matrix (Bits aux) (Bits aux) ℂ
  instrs : List (Instr (n + aux))
  out : Fin n → Fin (n + aux)
  verdict : List Bool → Bool

namespace CompiledCircuit

variable {n : ℕ} (V : CompiledCircuit n)

/-- The initial logical width `w_{p,0}`. -/
abbrev width : ℕ := n + V.aux

/-- The number of instructions. -/
abbrev T : ℕ := V.instrs.length

/-- The instruction at index `t`. -/
def instr (t : Fin V.T) : Instr V.width := V.instrs.get t

/-- Is instruction `t` a measurement of the given kind (`added` or not)? -/
def isMeas (added : Bool) (t : Fin V.T) : Bool :=
  match V.instr t with
  | Instr.meas _ b => b == added
  | Instr.gate _ _ => false

/-- The outcomes of the measurements of the given kind among the instructions before `t`, in
order, read from a record `rec` that assigns an outcome to every instruction index. -/
def recordBefore (added : Bool) (rec : Fin V.T → Bool) (t : ℕ) : List Bool :=
  ((List.finRange V.T).filter (fun s => decide (s.val < t) && V.isMeas added s)).map rec

/-- The gate applied at instruction `t` once its control is resolved: `G' := G` for an
unconditional gate, and `G' := I` or `G` according to the control bit (Protocol 6.9, step 2(a)).
A measurement instruction gives the identity. -/
def resolved (rec : Fin V.T → Bool) (t : Fin V.T) : LGate (Fin V.width) :=
  match V.instr t with
  | Instr.gate none G => G
  | Instr.gate (some f) G => if f (V.recordBefore true rec t.val) then G else LGate.id
  | Instr.meas _ _ => LGate.id

/-- The control bit that is broadcast at instruction `t` (`true` for an unconditional gate). -/
def control (rec : Fin V.T → Bool) (t : Fin V.T) : Bool :=
  match V.instr t with
  | Instr.gate (some f) _ => f (V.recordBefore true rec t.val)
  | _ => true

/-- The wire measured at instruction `t`, if it is a measurement. -/
def measured (t : Fin V.T) : Option (Fin V.width) :=
  match V.instr t with
  | Instr.meas a _ => some a
  | Instr.gate _ _ => none

/-- A wire is live before instruction index `t` if no earlier instruction measured it. -/
def live (t : ℕ) (a : Fin V.width) : Bool :=
  (List.finRange V.T).all (fun s => !(decide (s.val < t) && (V.measured s == some a)))

/-- The ordered list `W` of current wire labels before instruction index `t` (Protocol 6.9,
step 1 and step 2(b): the initial order with the measured wires deleted). -/
def wires (t : ℕ) : List (Fin V.width) := (List.finRange V.width).filter (V.live t)

/-- The numbers `g_p` and `m_p` of unitary and of measurement instructions (Protocol 6.10). -/
def numGates : ℕ := (V.instrs.filter (fun I => match I with | Instr.gate _ _ => true | _ => false)).length

def numMeas : ℕ := (V.instrs.filter (fun I => match I with | Instr.meas _ _ => true | _ => false)).length

/-- The number `r_p` of added measurements. -/
def numAdded : ℕ :=
  (V.instrs.filter (fun I => match I with | Instr.meas _ true => true | _ => false)).length

/-! ### Semantics -/

/-- The operation of instruction `t` on the wires of the circuit, on the branch where the
measurements have the outcomes `rec`: the resolved gate, or the projection of the measured wire
onto the recorded outcome. -/
def instrOp (rec : Fin V.T → Bool) (t : Fin V.T) :
    Matrix (Bits V.width) (Bits V.width) ℂ :=
  match V.instr t with
  | Instr.gate _ _ => (V.resolved rec t).op
  | Instr.meas a _ => wireProj a (rec t)

/-- The operator of the whole circuit on the branch `rec`: the instructions applied in order
(the first instruction is the rightmost factor). -/
def branchOp (rec : Fin V.T → Bool) : Matrix (Bits V.width) (Bits V.width) ℂ :=
  ((List.finRange V.T).map (V.instrOp rec)).reverse.prod

/-- The input operator `X` on the input wires together with the auxiliary state on the
auxiliary wires. -/
def withAux (X : Matrix (Bits n) (Bits n) ℂ) : Matrix (Bits V.width) (Bits V.width) ℂ :=
  fun u u' => X (fun i => u (Fin.castAdd V.aux i)) (fun i => u' (Fin.castAdd V.aux i)) *
    V.ω (fun j => u (Fin.natAdd n j)) (fun j => u' (Fin.natAdd n j))

/-- The operator on the output wires, in output order, with all other wires traced out. -/
def outState (Y : Matrix (Bits V.width) (Bits V.width) ℂ) : Matrix (Bits n) (Bits n) ℂ :=
  fun o o' => ∑ u : Bits V.width, ∑ u' : Bits V.width,
    if (u ∘ V.out = o ∧ u' ∘ V.out = o' ∧ ∀ a, a ∉ Set.range V.out → u a = u' a)
      then Y u u' else 0

/-- The output of the circuit on input operator `X` on the branch `rec`. -/
def branchOut (rec : Fin V.T → Bool) (X : Matrix (Bits n) (Bits n) ℂ) :
    Matrix (Bits n) (Bits n) ℂ :=
  V.outState (sandwich (V.branchOp rec) (V.withAux X))

/-- The verifier's decision on the branch `rec`. -/
def decision (rec : Fin V.T → Bool) : Bool := V.verdict (V.recordBefore false rec V.T)

/-- A record that is `false` at the instructions that are not measurements (so that each
measurement history is counted once). -/
def IsRecord (rec : Fin V.T → Bool) : Prop :=
  ∀ t, V.measured t = none → rec t = false

/-- The syntactic conditions of §6.2: the auxiliary state is a density operator; a measured wire
is not used by later instructions; the two wires of a `CNOT` are distinct; the output wires are
distinct, and they are exactly the wires that are never measured ("Every non-output wire is
measured"). -/
structure WellFormed : Prop where
  aux_density : V.ω.PosSemidef ∧ V.ω.trace = 1
  out_injective : Function.Injective V.out
  out_iff : ∀ a, a ∈ Set.range V.out ↔ V.live V.T a = true
  uses_live : ∀ t : Fin V.T, match V.instr t with
    | Instr.gate _ LGate.id => True
    | Instr.gate _ (LGate.X a) => V.live t.val a = true
    | Instr.gate _ (LGate.Z a) => V.live t.val a = true
    | Instr.gate _ (LGate.H a) => V.live t.val a = true
    | Instr.gate _ (LGate.CNOT c d) => V.live t.val c = true ∧ V.live t.val d = true ∧ c ≠ d
    | Instr.meas a _ => V.live t.val a = true

/-- **The compiled circuit implements the projective verification `{Π, I − Π}`** in the form
proved by Lemma 6.5 (p.35): for every value `b` of the added measurement outcomes and every
decision `f`, the sum of the output operators over the measurement histories with these added
outcomes and this decision is `2^{−r_p} Π_f X Π_f`. This is the coefficient of
`|b⟩⟨b|_B ⊗ |f⟩⟨f|_F` in the identity of Lemma 6.5. It is asked for every operator `X`, which
gives the identity "jointly with any reference register".

`b` is a record; only its values at the added measurements matter. -/
def Implements (proj : Matrix (Bits n) (Bits n) ℂ) : Prop :=
  open Classical in
  ∀ (b : Fin V.T → Bool) (f : Bool) (X : Matrix (Bits n) (Bits n) ℂ),
    (∑ rec : Fin V.T → Bool,
      if V.IsRecord rec ∧ (∀ t, V.isMeas true t = true → rec t = b t) ∧ V.decision rec = f
        then V.branchOut rec X else 0) =
    ((1 / 2 : ℂ) ^ V.numAdded) •
      ((if f then proj else 1 - proj) * X * (if f then proj else 1 - proj))

end CompiledCircuit

end QFairEx


