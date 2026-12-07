-- Prove2me | Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount
-- name    : ConstOverheadCompile_Main_Supplement_TCount
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-06T20:26:01.533805+00:00
-- url     : https://prove2.me/theorems/d58b616c-15df-50d0-bf43-1665a46b862d
-- title:
--   Worst-case and expected gate counts, free Cliffords, and equatorial product states
-- statement:
--   The Clifford generators H, S, CNOT are free in the T-count model. CliffordTS also contains T. CliffordRot allows arbitrary single-qubit Z rotations and Clifford generators. The counted source rotations have angle outside (π/2)ℤ. The one-gate rotCircuit applies R(θ) on one wire.
--
--   maxCountIn takes the maximum gate count over a finite adaptive circuit's branches. expectedCountIn computes the expectation over measurement outcomes for the specified input density operator. Its recursion passes unnormalized projected states to the two children of a measurement. A gate in the counted set contributes the trace of the state arriving at that node. Taking the set of all gates counts every unitary gate. Taking the singleton containing T counts T gates.
--
--   The state-preparation definitions specify a zero input, an arbitrary pure product density operator, and the equatorial target ⊗ⱼ R(θⱼ)|+⟩. appendZeroDM tensors any data density operator with the required clean ancillas. Output accuracy uses the mission's existing channel on the data register.
-- source:
--   Chenyi Zhang, Xinyu Tan, Robin Kothari, David Gosset and Craig Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397, SHA-256 b848604016de1821f5f693c59f328e0b2a9e535bca0b37bb664e6f40dbe3681f. Gate models on p. 2, Remarks 4 and 8 on pp. 7–9, and the expected-cost lower bounds of Appendix A on pp. 16–17.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

/-- The phase gate `S = R(π/2) = diag(1, i)` (a Clifford gate). -/
noncomputable def sGate : Gate := Gate.ofMatrix1 (rot (Real.pi / 2))

/-- The `T` gate `diag(1, e^{iπ/4})`, the gate counted by the T-count. -/
noncomputable def tGate : Gate := Gate.ofMatrix1 gateT

/-- Remarks 4 and 8 and Proposition 15 ("the model where Cliffords are free", p.2): the gate set
`{H, S, CNOT, T}`, i.e. Clifford+T with the Clifford generators `H`, `S`, `CNOT` available as
free gates. (`T† = T S³` and `S† = S³`, so the inverses have the same T-count as the forward gates.) -/
def CliffordTS : Set Gate := CliffordT ∪ {sGate}

/-- Remark 8, p.9: the input gate set of "a circuit with an arbitrary number of Cliffords and `G`
single-qubit `Z`-rotations": the Clifford generators `H`, `S`, `CNOT` and every `Z`-rotation
`R(θ) = diag(1, e^{iθ})`, `θ ∈ ℝ`. -/
def CliffordRot : Set Gate :=
  {Gate.ofMatrix1 hadamard, sGate, Gate.ofMatrix2 cnot} ∪
    {g | ∃ θ : ℝ, g = Gate.ofMatrix1 (rot θ)}

/-- The non-Clifford `Z`-rotations: `R(θ)` with `θ` not an integer multiple of `π/2` (the
multiples of `π/2` give `I, S, Z, S†`, which are Cliffords). These are the rotations counted in
Remark 8. -/
def nonCliffordRot : Set Gate :=
  {g | ∃ θ : ℝ, (∀ k : ℤ, θ ≠ k * (Real.pi / 2)) ∧ g = Gate.ofMatrix1 (rot θ)}

/-- The one-gate circuit applying `R(θ)` to a single wire (Proposition 15's target). -/
noncomputable def rotCircuit (θ : ℝ) : AdaptiveCircuit {Gate.ofMatrix1 (rot θ)} 1 :=
  .gate ⟨Gate.ofMatrix1 (rot θ), rfl, ⟨fun _ => 0, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩⟩ .done

/-- The density operator `|0⟩⟨0| ⊗ |0^n⟩⟨0^n|` on a one-dimensional reference system times `n`
qubits: the all-zeros input to which a state-preparation circuit is applied (Proposition 14). -/
def zeroDataDM (n : ℕ) : Matrix (Fin 1 × Qubits n) (Fin 1 × Qubits n) ℂ :=
  Matrix.of fun x y => if x.2 = (fun _ => false) ∧ y.2 = (fun _ => false) then 1 else 0

/-- The product state `|ψ⟩ = ⊗_{j} |v_j⟩` (`v_j ∈ ℂ²`, qubit `j` on wire `j`) as the density
operator `|0⟩⟨0| ⊗ |ψ⟩⟨ψ|` on a one-dimensional reference system times `n` qubits
(Proposition 14). -/
def productDM {n : ℕ} (v : Fin n → EuclideanSpace ℂ Bool) :
    Matrix (Fin 1 × Qubits n) (Fin 1 × Qubits n) ℂ :=
  Matrix.of fun x y => (∏ j : Fin n, v j (x.2 j)) * star (∏ j : Fin n, v j (y.2 j))

/-- Appendix A, p.16. Each qubit is prepared in R(θⱼ)|+⟩. The one-dimensional reference
matches the input and output types of dataChannelRef at reference dimension one. -/
noncomputable def equatorialProductDM {n : ℕ} (θ : Fin n → ℝ) :
    Matrix (Fin 1 × Qubits n) (Fin 1 × Qubits n) ℂ :=
  productDM (fun j => WithLp.toLp 2 (resourceVec (θ j)))

/-- The all-zero density operator on the full quantum input register, without a reference. -/
def zeroInputDM (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (zeroDataDM n).submatrix (fun x => (0, x)) (fun y => (0, y))

/-- The input ρ on the first n wires with a zero-initialized ancillary register on the last a. -/
def appendZeroDM {n : ℕ} (a : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ :=
  Matrix.of fun x y =>
    if (∀ j : Fin a, x (Fin.natAdd n j) = false) ∧
       (∀ j : Fin a, y (Fin.natAdd n j) = false) then
      ρ (fun i => x (Fin.castAdd a i)) (fun i => y (Fin.castAdd a i))
    else 0

end ConstOverheadCompile.Main.Supplement

namespace ConstOverheadCompile.Main.AdaptiveCircuit

open QAlgorithms

variable {S : Set Gate} {n : ℕ}

open Classical in
/-- The worst-case number of gates from `P` (e.g. the T-count, `P = {T}`): the maximum, over all
execution branches, of the number of gates of `P` applied on that branch. Measurements are not
gates. -/
noncomputable def maxCountIn (P : Set Gate) : AdaptiveCircuit S n → ℕ
  | done => 0
  | gate g k => (if g.gate ∈ P then 1 else 0) + maxCountIn P k
  | measure _ k => max (maxCountIn P (k false)) (maxCountIn P (k true))

open scoped Matrix

open Classical in
/-- Born-weighted count of gates in P. At a node the input σ is the unnormalized
post-measurement state, whose trace is the probability of reaching that node. A counted
gate contributes this probability. A measurement passes each unnormalized projected state
to its own subtree. With a density operator at the root the result is the expected count. -/
noncomputable def expectedCountIn (P : Set Gate) :
    AdaptiveCircuit S n → Matrix (Qubits n) (Qubits n) ℂ → ℝ
  | done, _ => 0
  | gate g k, σ =>
      let U := embedOp g.gate.mat g.wires
      (if g.gate ∈ P then σ.trace.re else 0) + expectedCountIn P k (U * σ * Uᴴ)
  | measure q k, σ =>
      expectedCountIn P (k false) (proj q false * σ * (proj q false)ᴴ) +
        expectedCountIn P (k true) (proj q true * σ * (proj q true)ᴴ)

end ConstOverheadCompile.Main.AdaptiveCircuit


