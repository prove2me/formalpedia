-- Prove2me | Definitions.hex_e3.hex_74.Def_FTInterfacesQLDPC_Circuits
-- name    : FTInterfacesQLDPC_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:02.324738+00:00
-- url     : https://prove2.me/theorems/e3742f6e-55b1-5ad1-82e0-7b8dd5481c45
-- title:
--   Quantum circuits over the gate set $A$ and their noisy realization
-- statement:
--   The circuit model of Section 2.3.
--
--   **Gate set.** $A$ consists of the idle gate (on a quantum or a classical wire), initialization of $|0\rangle$, measurement in the computational basis (quantum input, classical output), the unitaries CNOT, $H$ and $T=\mathrm{diag}(1,e^{i\pi/4})$, and their classically controlled versions (the control bit is an input and is passed through). Each gate $g$ realizes a channel $\mathcal T_g$; classical wires carry states diagonal in the computational basis.
--
--   **Circuits (Definition 10).** A circuit $\Phi$ of depth $d$ has layers of wires $\Delta_0,\dots,\Delta_d$, each wire quantum or classical; layer $i$ applies gates from $A$ whose input registers partition $\Delta_{i-1}$ and whose output registers partition a superset $\Delta_i'\supseteq\Delta_i$, the wires of $\Delta_i'\setminus\Delta_i$ being traced out. It realizes $\mathcal T_\Phi=\mathcal T_d\circ\cdots\circ\mathcal T_1$ (eqs. (14)–(15)). Its size $|\Phi|$ is the number of locations (gates), and it operates on $x_q=\max_i|\Delta_i^q|$ qubits (eq. (13)).
--
--   **Noise (Definition 11).** Under stochastic circuit-level noise with parameter $\delta$ every location realizes
--   $$\tilde{\mathcal T}_g=(1-\delta)\mathcal T_g+\delta\,\mathcal Z ,$$
--   where $\mathcal Z$ is an arbitrary channel with the same input and output systems as $\mathcal T_g$, possibly different at each location; $\tilde{\mathcal T}_\Phi$ is the composition of the noisy layers (eqs. (17)–(18)). Every statement about a noisy realization is required for every such choice of the fault channels. A circuit with quantum input and output comes with a labelling of its input and output wires by qubit registers.
--
--   These objects carry all interface and error-correction statements of the mission.
--
--   **Formalization Note** Layers and locations are $0$-indexed. A channel on a classical wire is required to read its input and write its output in the computational basis. The $s$-fold composition of channels is also defined here (it realizes $\Phi_{EC_r,s}$ of eq. (53) under noise).
-- source:
--   arXiv:2602.16948v2, Section 2.3, pp. 11-14 (gate set A, Definition 10, eqs. (13)-(15), Notation 1, Definition 11, eqs. (16)-(18), Definition 13)

import Mathlib
import Definitions.hex_79.hex_46.Def_FTInterfacesQLDPC_Channels

/-!
# Quantum circuits over the gate set `A` and their noisy realization

Christandl, Fawzi, Goswami, *Fault-tolerant interfaces for quantum LDPC codes*,
arXiv:2602.16948v2, Section 2.3 (pp. 11–14): the gate set `A`, Definition 10 (quantum circuit,
eqs. (13)–(15)), Notation 1 (locations, size), Definition 11 (stochastic circuit-level noise,
eqs. (16)–(18)).

Conventions.
* Every wire carries a two-dimensional system; a classical wire carries a state diagonal in the
  computational basis. Wires of layer `i` are `Fin (w i)`; `kind i j` says whether wire `j` of
  layer `i` is quantum or classical.
* The gate set `A` is: the idle gate (on a quantum or a classical wire), initialization of `|0⟩`,
  computational-basis measurement (quantum input, classical output), `CNOT`, Hadamard `H`, `T`,
  and their classically controlled versions (the control bit is an input and is passed through).
* Layer `t + 1` (`t : Fin d`) has `ℓ t` locations; its registers are given by the bijection
  `inReg t` between the input positions of its gates and the wires of layer `t`, and by the
  bijection `outReg t` between the output positions of its gates and the wires of layer `t + 1`
  together with `z t` discarded wires (`Δ'_{t+1} \ Δ_{t+1}`, traced out, eq. (15)).
-/

namespace FTInterfacesQLDPC

open Matrix

/-- Quantum or classical wire. -/
inductive WireKind
  | quantum
  | classical
  deriving DecidableEq

/-- The finite gate set `A` (Section 2.3, p. 11). -/
inductive GateA
  | idleQ | idleC | prep | meas | cnot | had | tgate | cCnot | cHad | cT
  deriving DecidableEq

namespace GateA

/-- Number of input wires. -/
def nin : GateA → ℕ
  | idleQ => 1 | idleC => 1 | prep => 0 | meas => 1 | cnot => 2 | had => 1 | tgate => 1
  | cCnot => 3 | cHad => 2 | cT => 2

/-- Number of output wires. -/
def nout : GateA → ℕ
  | idleQ => 1 | idleC => 1 | prep => 1 | meas => 1 | cnot => 2 | had => 1 | tgate => 1
  | cCnot => 3 | cHad => 2 | cT => 2

/-- Kind of each input wire (the control bit of a classically controlled gate is input `0`). -/
def inKind : (g : GateA) → Fin g.nin → WireKind
  | idleC, _ => .classical
  | cCnot, i => if i.val = 0 then .classical else .quantum
  | cHad, i => if i.val = 0 then .classical else .quantum
  | cT, i => if i.val = 0 then .classical else .quantum
  | _, _ => .quantum

/-- Kind of each output wire. -/
def outKind : (g : GateA) → Fin g.nout → WireKind
  | idleC, _ => .classical
  | meas, _ => .classical
  | cCnot, i => if i.val = 0 then .classical else .quantum
  | cHad, i => if i.val = 0 then .classical else .quantum
  | cT, i => if i.val = 0 then .classical else .quantum
  | _, _ => .quantum

end GateA

/-- The `CNOT` unitary on two qubits (control `0`, target `1`). -/
def cnotMat : Matrix (Qb (Fin 2)) (Qb (Fin 2)) ℂ :=
  Matrix.of fun x y => if x 0 = y 0 ∧ x 1 = y 1 + y 0 then 1 else 0

/-- The Hadamard unitary. -/
noncomputable def hadMat : Matrix (Qb (Fin 1)) (Qb (Fin 1)) ℂ :=
  Matrix.of fun x y => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (ZMod.val (x 0 * y 0))

/-- The `T = diag(1, e^{iπ/4})` unitary. -/
noncomputable def tMat : Matrix (Qb (Fin 1)) (Qb (Fin 1)) ℂ :=
  Matrix.of fun x y => if x = y then
    (if x 0 = 1 then Complex.exp (Complex.I * (Real.pi : ℂ) / 4) else 1) else 0

/-- Unitary conjugation channel `ρ ↦ U ρ U†`. -/
def conjChan {α : Type} [Fintype α] (U : Matrix α α ℂ) : Chan α α := fun ρ => U * ρ * Uᴴ

/-- Classically controlled `U`: the control is wire `0` (dephased), `U^b` acts on the wires
`1, …, k` for the control value `b`. -/
def ctrlMat {k : ℕ} (U : Matrix (Qb (Fin k)) (Qb (Fin k)) ℂ) (b : ZMod 2) :
    Matrix (Qb (Fin (k + 1))) (Qb (Fin (k + 1))) ℂ :=
  Matrix.of fun x y => if x 0 = b ∧ y 0 = b then
    (if b = 1 then U (fun i => x i.succ) (fun i => y i.succ)
      else if (fun i : Fin k => x i.succ) = (fun i => y i.succ) then 1 else 0) else 0

/-- Kraus channel of a classically controlled unitary. -/
def ctrlChan {k : ℕ} (U : Matrix (Qb (Fin k)) (Qb (Fin k)) ℂ) :
    Chan (Qb (Fin (k + 1))) (Qb (Fin (k + 1))) :=
  fun ρ => ∑ b : ZMod 2, ctrlMat U b * ρ * (ctrlMat U b)ᴴ

/-- Dephasing of the wires `S` of a register (making them classical). -/
def dephase {k : ℕ} (S : Fin k → Prop) [DecidablePred S] : Chan (Qb (Fin k)) (Qb (Fin k)) :=
  fun ρ => Matrix.of fun x y => if ∀ i, S i → x i = y i then ρ x y else 0

/-- The channel `T_g` realized by the gate `g` (Section 2.3). -/
noncomputable def GateA.chan : (g : GateA) → Chan (Qb (Fin g.nin)) (Qb (Fin g.nout))
  | .idleQ => id
  | .idleC => dephase (fun _ => True)
  | .prep => fun ρ => Matrix.of fun x y => if x = 0 ∧ y = 0 then ρ.trace else 0
  | .meas => dephase (fun _ => True)
  | .cnot => conjChan cnotMat
  | .had => conjChan hadMat
  | .tgate => conjChan tMat
  | .cCnot => ctrlChan cnotMat
  | .cHad => ctrlChan hadMat
  | .cT => ctrlChan tMat

/-- Definition 11: an admissible fault for the gate `g`: an arbitrary quantum channel with the same
input and output systems as `T_g` (classical input wires are read in the computational basis,
classical output wires are classical). -/
def GateA.IsFault (g : GateA) (Z : Chan (Qb (Fin g.nin)) (Qb (Fin g.nout))) : Prop :=
  IsChannel Z ∧ ∀ ρ, Z ρ = dephase (fun i => g.outKind i = .classical)
    (Z (dephase (fun i => g.inKind i = .classical) ρ))

/-- **Definition 10** (quantum circuit) of depth `d`. -/
structure Circuit where
  /-- depth -/
  d : ℕ
  /-- number of wires `|Δ_i|` of layer `i = 0, …, d` -/
  w : Fin (d + 1) → ℕ
  /-- quantum or classical -/
  kind : (i : Fin (d + 1)) → Fin (w i) → WireKind
  /-- number of locations of layer `t + 1` -/
  ℓ : Fin d → ℕ
  /-- gates of layer `t + 1`, from `A` -/
  gate : (t : Fin d) → Fin (ℓ t) → GateA
  /-- number of discarded output wires of layer `t + 1` -/
  z : Fin d → ℕ
  /-- input registers: the inputs of the gates partition the wires of layer `t` -/
  inReg : (t : Fin d) → (Σ l : Fin (ℓ t), Fin (gate t l).nin) ≃ Fin (w t.castSucc)
  /-- output registers: the outputs of the gates partition `Δ'_{t+1} ⊇ Δ_{t+1}` -/
  outReg : (t : Fin d) → (Σ l : Fin (ℓ t), Fin (gate t l).nout) ≃ Fin (w t.succ) ⊕ Fin (z t)
  /-- input wires have the kinds the gates expect -/
  inKind_ok : ∀ t l k, kind t.castSucc (inReg t ⟨l, k⟩) = (gate t l).inKind k
  /-- kept output wires have the kinds the gates produce -/
  outKind_ok : ∀ t l k i, outReg t ⟨l, k⟩ = Sum.inl i → kind t.succ i = (gate t l).outKind k

namespace Circuit

variable (C : Circuit)

/-- Index of the input layer `Δ_0`. -/
def first : Fin (C.d + 1) := ⟨0, Nat.succ_pos _⟩

/-- Notation 1: the size `|Φ|` (number of locations). -/
def size : ℕ := ∑ t, C.ℓ t

/-- Eq. (13): `x_q = max_i |Δ_i^q|`, the number of qubits the circuit operates on. -/
def qubitCount : ℕ :=
  Finset.univ.sup fun i => (Finset.univ.filter fun j => C.kind i j = .quantum).card

/-- Fault channels, one for every location (Definition 11: `Z` can differ in each location). -/
abbrev Faults := (t : Fin C.d) → (l : Fin (C.ℓ t)) →
  Chan (Qb (Fin (C.gate t l).nin)) (Qb (Fin (C.gate t l).nout))

/-- Every fault channel is admissible. -/
def ValidFaults (Z : C.Faults) : Prop := ∀ t l, (C.gate t l).IsFault (Z t l)

/-- Eq. (15) / (18): the channel of layer `t + 1` when location `l` realizes `G l`. -/
def layerChan (t : Fin C.d)
    (G : (l : Fin (C.ℓ t)) → Chan (Qb (Fin (C.gate t l).nin)) (Qb (Fin (C.gate t l).nout))) :
    Chan (Qb (Fin (C.w t.castSucc))) (Qb (Fin (C.w t.succ))) :=
  ptraceRight ∘
    reindexChan ((Equiv.piCurry fun l (_ : Fin (C.gate t l).nout) => ZMod 2).symm.trans
      ((Equiv.arrowCongr (C.outReg t) (Equiv.refl (ZMod 2))).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))) ∘
    piChan (α := fun l => Qb (Fin (C.gate t l).nin)) (β := fun l => Qb (Fin (C.gate t l).nout)) G ∘
    reindexChan ((Equiv.arrowCongr (C.inReg t).symm (Equiv.refl (ZMod 2))).trans
      (Equiv.piCurry fun l (_ : Fin (C.gate t l).nin) => ZMod 2))

/-- Composition of the layer channels `L_k ∘ ⋯ ∘ L_1` (eq. (14)). -/
def compose (L : (t : Fin C.d) → Chan (Qb (Fin (C.w t.castSucc))) (Qb (Fin (C.w t.succ)))) :
    (k : ℕ) → (hk : k ≤ C.d) → Chan (Qb (Fin (C.w C.first))) (Qb (Fin (C.w ⟨k, Nat.lt_succ_of_le hk⟩)))
  | 0, _ => id
  | k + 1, hk => L ⟨k, hk⟩ ∘ compose L k (Nat.le_of_succ_le hk)

/-- Eq. (14): the channel `T_Φ` realized by the circuit. -/
noncomputable def idealChan : Chan (Qb (Fin (C.w C.first))) (Qb (Fin (C.w (Fin.last C.d)))) :=
  C.compose (fun t => C.layerChan t fun l => (C.gate t l).chan) C.d le_rfl

/-- **Definition 11**, eqs. (16)–(18): the channel `T̃_Φ` of the noisy circuit under stochastic
circuit-level noise with parameter `δ`, every location `(t, l)` realizing
`(1 - δ) T_g + δ Z_{t,l}`. -/
noncomputable def noisyChan (δ : ℝ) (Z : C.Faults) :
    Chan (Qb (Fin (C.w C.first))) (Qb (Fin (C.w (Fin.last C.d)))) :=
  C.compose (fun t => C.layerChan t fun l => mix δ (C.gate t l).chan (Z t l)) C.d le_rfl

/-- All input wires are quantum. -/
def QuantumInput : Prop := ∀ j, C.kind C.first j = .quantum

/-- All output wires are quantum. -/
def QuantumOutput : Prop := ∀ j, C.kind (Fin.last C.d) j = .quantum

/-- A labelling of the input wires by `I` and of the output wires by `O`. -/
structure IO (I O : Type) where
  /-- input labels -/
  inp : I ≃ Fin (C.w C.first)
  /-- output labels -/
  out : O ≃ Fin (C.w (Fin.last C.d))

variable {C}

/-- The ideal channel with the input and output wires labelled by `I` and `O`. -/
noncomputable def IO.ideal {I O : Type} (io : C.IO I O) : Chan (Qb I) (Qb O) :=
  reindexChan (Equiv.arrowCongr io.out (Equiv.refl (ZMod 2))).symm ∘ C.idealChan ∘
    reindexChan (Equiv.arrowCongr io.inp (Equiv.refl (ZMod 2)))

/-- The noisy channel with the input and output wires labelled by `I` and `O`. -/
noncomputable def IO.noisy {I O : Type} (io : C.IO I O) (δ : ℝ) (Z : C.Faults) :
    Chan (Qb I) (Qb O) :=
  reindexChan (Equiv.arrowCongr io.out (Equiv.refl (ZMod 2))).symm ∘ C.noisyChan δ Z ∘
    reindexChan (Equiv.arrowCongr io.inp (Equiv.refl (ZMod 2)))

end Circuit

/-- A circuit with quantum input labelled by `I` and quantum output labelled by `O`. -/
structure IOCircuit (I O : Type) where
  /-- the circuit -/
  circ : Circuit
  /-- the labelling of its input and output wires -/
  io : circ.IO I O
  /-- the input is quantum -/
  qin : circ.QuantumInput
  /-- the output is quantum -/
  qout : circ.QuantumOutput

/-- The `s`-fold composition `T_{s-1} ∘ ⋯ ∘ T_0` of endomorphic superoperators. -/
def iterChan {α : Type} : (s : ℕ) → (Fin s → Chan α α) → Chan α α
  | 0, _ => id
  | s + 1, T => T (Fin.last s) ∘ iterChan s (fun i => T i.castSucc)

end FTInterfacesQLDPC


