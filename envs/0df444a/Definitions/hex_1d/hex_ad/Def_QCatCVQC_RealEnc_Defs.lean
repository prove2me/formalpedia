-- Prove2me | Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs
-- name    : QCatCVQC_RealEnc_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:52.117617+00:00
-- url     : https://prove2.me/theorems/1dadb64a-8871-5a71-bd72-df2989ad84b5
-- title:
--   Complex verifiers, the compiled real circuit, Y-freeness, the Kitaev Hamiltonian and the energy test (Appendix C)
-- statement:
--   A **complex QMA verifier** $V=U_T\cdots U_1$ over $\{H,T,\mathrm{CNOT},X,Z\}$ acts on $n$ witness qubits and $k$ ancillas in $|0\rangle$ and accepts iff qubit $0$ reads $1$: $P_V(\psi)=\langle\psi|\langle0|^{\otimes k}V^\dagger(|1\rangle\langle1|\otimes I)V|\psi\rangle|0\rangle^{\otimes k}$, with accept operator $E_V$.
--
--   **The compiled circuit** $\tilde V$ adds one encoding ancilla: real gates become $U_t\otimes I$, and each $T$ gate on wire $i$ becomes $C_Z$ then $C_H$ (controlled by $i$, target the ancilla), $C_H=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes H$, $C_Z=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes Z$. Also $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, $|\mp Y\rangle=(|0\rangle\mp i|1\rangle)/\sqrt2$, $A_T=\mathrm{diag}(1,1/\sqrt2)$, $B_T=\mathrm{diag}(0,1/\sqrt2)$.
--
--   **Definition 19.** An $r$-qubit gate $U$ is Y-free if $2^{-r}\mathrm{Tr}(PU)=0$ for every Pauli string $P$ containing a $Y$.
--
--   **The Kitaev Hamiltonian** with a unary clock of $T'$ qubits: $H_{\mathrm{clock}}$ penalizes illegal clock patterns, $H_{\mathrm{in}}$ the clean ancillas at time $0$ (the encoding ancilla is unrestricted), $H_{\mathrm{out}}$ rejection at time $T'$, and $H_{\mathrm{prop}}=\sum_t\frac12N_t(I-|1\rangle\langle0|_{c_t}\otimes\tilde G_t-|0\rangle\langle1|_{c_t}\otimes\tilde G_t^\dagger)$. The **history state** is $(T'+1)^{-1/2}\sum_t\tilde G_t\cdots\tilde G_1|\psi,0^k,-Y\rangle\otimes|\hat t\rangle$.
--
--   **The energy test** [MF16] samples a Pauli string $P\in\{I,X,Z\}^r$ with probability $|d_P|/D$, $D=\sum_P|d_P|$, measures each qubit in the $X$ or $Z$ basis, and accepts iff the measured eigenvalue of $P$ has sign opposite to $d_P$.
--
--   **Formalization Note** All objects are matrices on qubit registers; the work wires are $0,\dots,n+k-1$, the encoding ancilla is wire $n+k$, the clock follows.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 68-73 (PDF 71-76), Appendix C: the complex verifier, Section C.1, Definition 19, Section C.2, Section C.3

import Mathlib
import Definitions.hex_81.hex_33.Def_QCatCVQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

/-! # Post-hoc verification of complex Hamiltonians (Appendix C)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Appendix C (pp. 68–74, PDF 71–77).

A complex QMA verifier `V = U_T ⋯ U_1` acts on `n` witness qubits (wires `0 … n−1`) and `k` ancillas
`|0⟩` (wires `n … n+k−1`), uses gates from `{H, T, CNOT, X, Z}`, and accepts iff wire `0` reads `1`.
The compiled circuit `\tilde V` acts on these `w = n + k` work wires and one encoding ancilla `anc`
(wire `w`). The Kitaev Hamiltonian adds a unary clock of `T'` qubits (wires `w+1 … w+T'`). -/

/-- The single-qubit matrices `H`, `T`, `X`, `Z`, `Y`, `S†`, `J`, `A_T`, `B_T` (rows = output). -/
def matH : Matrix Bool Bool ℂ := fun a b => (if a && b then -1 else 1) / (Real.sqrt 2 : ℂ)
def matT : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun a => if a then Complex.exp (Real.pi / 4 * Complex.I) else 1
def matX : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1
def matZ : Matrix Bool Bool ℂ := Matrix.diagonal fun a => if a then -1 else 1
def matY : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else if a then Complex.I else -Complex.I
def matSdag : Matrix Bool Bool ℂ := Matrix.diagonal fun a => if a then -Complex.I else 1
/-- `J = [[0, −1], [1, 0]]`. -/
def matJ : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else if a then 1 else -1
/-- `A_T = diag(1, 1/√2)`. -/
def matAT : Matrix Bool Bool ℂ := Matrix.diagonal fun a => if a then 1 / (Real.sqrt 2 : ℂ) else 1
/-- `B_T = diag(0, 1/√2)`. -/
def matBT : Matrix Bool Bool ℂ := Matrix.diagonal fun a => if a then 1 / (Real.sqrt 2 : ℂ) else 0

/-- `|−Y⟩ = (|0⟩ − i|1⟩)/√2`. -/
def minusY : Bool → ℂ := fun a => if a then -Complex.I / (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)
/-- `|+Y⟩ = (|0⟩ + i|1⟩)/√2`. -/
def plusY : Bool → ℂ := fun a => if a then Complex.I / (Real.sqrt 2 : ℂ) else 1 / (Real.sqrt 2 : ℂ)

/-- A two-qubit operator `A ⊗ B` on `{0,1}^2` (wire `0` = the work qubit, wire `1` = `anc`), in the
basis `|0,0⟩, |0,1⟩, |1,0⟩, |1,1⟩`. -/
def kr2 (A B : Matrix Bool Bool ℂ) : Matrix (Bits 2) (Bits 2) ℂ :=
  Matrix.of fun y y' => A (y 0) (y' 0) * B (y 1) (y' 1)

/-- `C_H = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ H` on (work, anc). -/
def CH2 : Matrix (Bits 2) (Bits 2) ℂ := kr2 (proj (ket false)) 1 + kr2 (proj (ket true)) matH
/-- `C_Z = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Z` on (work, anc). -/
def CZ2 : Matrix (Bits 2) (Bits 2) ℂ := kr2 (proj (ket false)) 1 + kr2 (proj (ket true)) matZ

/-- A single-qubit gate `M` on wire `i` of `m` wires. -/
def on1 {m : ℕ} (i : Fin m) (M : Matrix Bool Bool ℂ) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun y y' => if ∀ k, k ≠ i → y k = y' k then M (y i) (y' i) else 0

/-- `|0⟩⟨0|_c ⊗ I + |1⟩⟨1|_c ⊗ M_t`: the gate `M` on wire `t` controlled by wire `c`. -/
def ctrl {m : ℕ} (c t : Fin m) (M : Matrix Bool Bool ℂ) : Matrix (Bits m) (Bits m) ℂ :=
  on1 c (proj (ket false)) + on1 c (proj (ket true)) * on1 t M

/-- The gates of a complex verifier on `w` work wires. -/
inductive CGate (w : ℕ) where
  | H (i : Fin w)
  | T (i : Fin w)
  | X (i : Fin w)
  | Z (i : Fin w)
  | CNOT (c t : Fin w)

/-- A work wire as a wire of a larger register. -/
def wireUp {w m : ℕ} (h : w ≤ m) (i : Fin w) : Fin m := Fin.castLE h i

/-- The matrix of a gate on a register of `m ≥ w` wires (acting on the work wires). -/
def CGate.mat {w m : ℕ} (h : w ≤ m) : CGate w → Matrix (Bits m) (Bits m) ℂ
  | .H i => on1 (wireUp h i) matH
  | .T i => on1 (wireUp h i) matT
  | .X i => on1 (wireUp h i) matX
  | .Z i => on1 (wireUp h i) matZ
  | .CNOT c t => ctrl (wireUp h c) (wireUp h t) matX

/-- A gate list is well formed: `CNOT` has distinct control and target. -/
def CGate.Valid {w : ℕ} : CGate w → Prop
  | .CNOT c t => c ≠ t
  | _ => True

/-- The unitary `V = U_T ⋯ U_1` on `m ≥ w` wires. -/
def circMat {w m : ℕ} (h : w ≤ m) (gs : List (CGate w)) : Matrix (Bits m) (Bits m) ℂ :=
  gs.foldl (fun U g => g.mat h * U) 1

/-- The accept operator `E_V = (I ⊗ ⟨0|^{⊗k}) V† Π^{acc} V (I ⊗ |0⟩^{⊗k})` on the `n` witness wires,
`Π^{acc}` = wire `0` reads `1` (Appendix C, pp. 68 and 73). -/
def EV (n k : ℕ) (gs : List (CGate (n + k))) (h0 : 0 < n + k) :
    Matrix (Bits n) (Bits n) ℂ :=
  let Jm : Matrix (Bits (n + k)) (Bits n) ℂ := Matrix.of fun y v =>
    if ∀ u : Fin (n + k), (∀ t : Fin n, u.val = t.val → y u = v t) ∧ (n ≤ u.val → y u = false)
    then 1 else 0
  let U := circMat (le_refl _) gs
  Jmᴴ * Uᴴ * on1 ⟨0, h0⟩ (proj (ket true)) * U * Jm

/-- The acceptance probability `P_V(ψ) = ⟨ψ|E_V|ψ⟩`. -/
def PV (n k : ℕ) (gs : List (CGate (n + k))) (h0 : 0 < n + k) (ψ : Bits n → ℂ) : ℝ :=
  expect (EV n k gs h0) ψ

/-- The gates of the compiled circuit on the `w` work wires and `anc` (wire `w`). -/
inductive RGate (w : ℕ) where
  | real (g : CGate w)
  | cz (i : Fin w)
  | ch (i : Fin w)

/-- The matrix of a compiled gate on `m ≥ w + 1` wires (`anc` = wire `w`): `U_t ⊗ I_anc`, `C_Z` or
`C_H` with control the work wire `i` and target `anc`. -/
def RGate.mat {w m : ℕ} (h : w + 1 ≤ m) : RGate w → Matrix (Bits m) (Bits m) ℂ
  | .real g => g.mat (Nat.le_of_succ_le h)
  | .cz i => ctrl (wireUp (Nat.le_of_succ_le h) i) ⟨w, h⟩ matZ
  | .ch i => ctrl (wireUp (Nat.le_of_succ_le h) i) ⟨w, h⟩ matH

/-- **The compiled circuit `\tilde V`** (Appendix C.1, p. 70): real gates `U_t ⊗ I_anc`; each `T` gate
on wire `i` becomes `C_Z` followed by `C_H` (controlled by `i`, target `anc`). -/
def compileC {w : ℕ} (gs : List (CGate w)) : List (RGate w) :=
  gs.flatMap fun g => match g with
    | .T i => [.cz i, .ch i]
    | g => [.real g]

/-- The unitary of the compiled circuit on `m ≥ w + 1` wires. -/
def rcircMat {w m : ℕ} (h : w + 1 ≤ m) (gs : List (RGate w)) : Matrix (Bits m) (Bits m) ℂ :=
  gs.foldl (fun U g => g.mat h * U) 1

/-- `|ψ⟩|0⟩^{⊗k}` on the `n + k` work wires. -/
def padZeros (n k : ℕ) (ψ : Bits n → ℂ) : Bits (n + k) → ℂ :=
  fun y => if ∀ u : Fin (n + k), n ≤ u.val → y u = false then
    ψ (fun t => y (Fin.castLE (Nat.le_add_right n k) t)) else 0

/-- A vector on the work wires tensored with a vector on `anc` (wire `w` of `w + 1`). -/
def withAnc {w : ℕ} (α : Bits w → ℂ) (a : Bool → ℂ) : Bits (w + 1) → ℂ :=
  fun y => α (fun t => y (Fin.castSucc t)) * a (y (Fin.last w))

/-- The acceptance probability `P_{\tilde V}(χ)` of the compiled circuit on a state `χ` of the witness
and encoding-ancilla registers (`χ : {0,1}^n × {0,1} → ℂ`), the `k` clean ancillas in `|0⟩`. -/
def PVtilde (n k : ℕ) (gs : List (CGate (n + k))) (h0 : 0 < n + k) (χ : Bits n × Bool → ℂ) : ℝ :=
  let v : Bits (n + k + 1) → ℂ := fun y =>
    padZeros n k (fun t => χ (t, y (Fin.last _))) (fun t => y (Fin.castSucc t))
  let U := rcircMat (le_refl _) (compileC gs)
  let Pacc := on1 (⟨0, Nat.lt_succ_of_lt h0⟩ : Fin (n + k + 1)) (proj (ket true))
  expect (Uᴴ * Pacc * U) v

/-! ## Pauli strings and Y-freeness -/

/-- Single-qubit Paulis. -/
inductive Pauli1 where
  | I | X | Y | Z
  deriving DecidableEq

instance : Fintype Pauli1 where
  elems := {Pauli1.I, Pauli1.X, Pauli1.Y, Pauli1.Z}
  complete := by intro x; cases x <;> simp

/-- The matrix of a single-qubit Pauli. -/
def Pauli1.mat : Pauli1 → Matrix Bool Bool ℂ
  | .I => 1
  | .X => matX
  | .Y => matY
  | .Z => matZ

/-- The matrix of a Pauli string on `r` qubits, `P = P_0 ⊗ ⋯ ⊗ P_{r−1}`. -/
def pauliMat {r : ℕ} (P : Fin r → Pauli1) : Matrix (Bits r) (Bits r) ℂ :=
  Matrix.of fun y y' => ∏ k, (P k).mat (y k) (y' k)

/-- The Pauli coefficient `2^{-r} Tr(P U)`. -/
def pauliCoeff {r : ℕ} (U : Matrix (Bits r) (Bits r) ℂ) (P : Fin r → Pauli1) : ℂ :=
  (pauliMat P * U).trace / 2 ^ r

/-- **Definition 19** (p. 72): an `r`-qubit gate `U` is **Y-free** if its Pauli coefficient
`2^{-r} Tr(P U)` vanishes for every Pauli string `P` containing a `Y`. -/
def YFree {r : ℕ} (U : Matrix (Bits r) (Bits r) ℂ) : Prop :=
  ∀ P : Fin r → Pauli1, (∃ k, P k = .Y) → pauliCoeff U P = 0

/-- A matrix with real entries in the computational basis. -/
def IsRealMat {ι : Type*} (U : Matrix ι ι ℂ) : Prop := ∀ i j, (U i j).im = 0

/-- `U` is a real linear combination of tensor products of `I`, `X`, `Z`. -/
def InRealIXZSpan {r : ℕ} (U : Matrix (Bits r) (Bits r) ℂ) : Prop :=
  ∃ d : (Fin r → Pauli1) → ℝ, (∀ P, (∃ k, P k = .Y) → d P = 0) ∧
    U = ∑ P, ((d P : ℝ) : ℂ) • pauliMat P

/-! ## The unary-clock Kitaev Hamiltonian ([KSV02]) of a compiled circuit -/

/-- Projector onto wire `i` reading `b`. -/
def projW {m : ℕ} (i : Fin m) (b : Bool) : Matrix (Bits m) (Bits m) ℂ := on1 i (proj (ket b))

/-- The clock wire `c_t` (`t = 1 … T'`) in the register of `w + 1 + T'` wires. -/
def clockW (w T' : ℕ) (t : ℕ) (h : 1 ≤ t ∧ t ≤ T') : Fin (w + 1 + T') := ⟨w + t, by omega⟩

/-- **The Kitaev Hamiltonian `H_{\tilde V}`** with a unary clock ([KSV02]) for compiled gates
`G_1, …, G_{T'}` on the `w` work wires and `anc`, `n` witness wires, the clean ancillas the work wires
`n … w−1`, output wire `0`:
* `H_clock = Σ_{t<T'} |0⟩⟨0|_{c_t} ⊗ |1⟩⟨1|_{c_{t+1}}` (illegal clock patterns);
* `H_in = Σ_{j = n}^{w−1} |1⟩⟨1|_j ⊗ |0⟩⟨0|_{c_1}` (clean ancillas at time `0`; `anc` is unrestricted);
* `H_out = |0⟩⟨0|_0 ⊗ |1⟩⟨1|_{c_{T'}}` (rejection at the final time);
* `H_prop = Σ_t ½ N_t (I − |1⟩⟨0|_{c_t} ⊗ G_t − |0⟩⟨1|_{c_t} ⊗ G_t^†)`, with
  `N_t = |1⟩⟨1|_{c_{t−1}} ⊗ |0⟩⟨0|_{c_{t+1}}` (the factor on `c_0`, `c_{T'+1}` omitted). -/
def kitaevH (n w : ℕ) (gs : List (RGate w)) (hw : n ≤ w) (h0 : 0 < w) :
    Matrix (Bits (w + 1 + gs.length)) (Bits (w + 1 + gs.length)) ℂ :=
  let T' := gs.length
  let m := w + 1 + T'
  let hm : w + 1 ≤ m := Nat.le_add_right _ _
  let c (t : ℕ) : Option (Fin m) := if h : 1 ≤ t ∧ t ≤ T' then some (clockW w T' t h) else none
  let pr (t : ℕ) (b : Bool) : Matrix (Bits m) (Bits m) ℂ :=
    match c t with | some i => projW i b | none => 1
  let flipUp (t : ℕ) : Matrix (Bits m) (Bits m) ℂ :=
    match c t with | some i => on1 i (fun a b => if a = true ∧ b = false then 1 else 0) | none => 0
  let Hclock := ∑ t ∈ Finset.Ico 1 T', pr t false * pr (t + 1) true
  let Hin := ∑ j ∈ Finset.Ico n w, (if h : j < m then projW ⟨j, h⟩ true else 0) * pr 1 false
  let Hout := projW ⟨0, by omega⟩ false * pr T' true
  let Hprop := ∑ t ∈ Finset.Icc 1 T',
    let G := (gs.getD (t - 1) (.real (.X ⟨0, h0⟩))).mat hm
    (1 / 2 : ℂ) • ((if t ≥ 2 then pr (t - 1) true else 1) * (if t < T' then pr (t + 1) false else 1) *
      (1 - flipUp t * G - (flipUp t)ᴴ * Gᴴ))
  Hclock + Hin + Hout + Hprop

/-- The unary clock state `|t̂⟩ = |1^t 0^{T'−t}⟩` on the clock wires, tensored with a work+anc vector. -/
def withClock (w T' : ℕ) (v : Bits (w + 1) → ℂ) (t : ℕ) : Bits (w + 1 + T') → ℂ :=
  fun y => if ∀ s : Fin T', y ⟨w + 1 + s.val, by omega⟩ = decide (s.val < t) then
    v (fun i => y (Fin.castLE (Nat.le_add_right _ _) i)) else 0

/-- **The history state** `|η⟩ = (T'+1)^{-1/2} Σ_{t=0}^{T'} G_t ⋯ G_1 |ψ, 0^k, −Y⟩ ⊗ |t̂⟩` of the
compiled circuit on the witness `ψ`. -/
def historyState (n k : ℕ) (gs : List (RGate (n + k))) (ψ : Bits n → ℂ) :
    Bits (n + k + 1 + gs.length) → ℂ :=
  let v0 : Bits (n + k + 1) → ℂ := withAnc (padZeros n k ψ) minusY
  fun y => (1 / Real.sqrt (gs.length + 1) : ℂ) * ∑ t ∈ Finset.range (gs.length + 1),
    withClock (n + k) gs.length (rcircMat (le_refl _) (gs.take t) *ᵥ v0) t y

/-- An operator on `m` qubits acting nontrivially on at most `r` of them. -/
def IsLocal {m : ℕ} (r : ℕ) (U : Matrix (Bits m) (Bits m) ℂ) : Prop :=
  ∃ S : Finset (Fin m), S.card ≤ r ∧
    (∀ y y', (∃ k, k ∉ S ∧ y k ≠ y' k) → U y y' = 0) ∧
    ∀ y y' z z', (∀ k ∈ S, y k = z k ∧ y' k = z' k) → (∀ k, k ∉ S → y k = y' k ∧ z k = z' k) →
      U y y' = U z z'

/-! ## The single-qubit Pauli energy test of Morimae–Fitzsimons [MF16] -/

/-- The basis change for measuring the Pauli string `P` with single-qubit `X`/`Z` measurements:
`H` on the qubits where `P_k = X`. -/
def basisChange {r : ℕ} (P : Fin r → Pauli1) : Matrix (Bits r) (Bits r) ℂ :=
  Matrix.of fun y y' => ∏ k, if P k = .X then matH (y k) (y' k) else if y k = y' k then 1 else 0

/-- `D = Σ_P |d_P|` for `H = Σ_P d_P P`. -/
def pauliWeight {r : ℕ} (H : Matrix (Bits r) (Bits r) ℂ) : ℝ := ∑ P, ‖pauliCoeff H P‖

open Classical in
/-- **The energy test with single-qubit `X`/`Z` measurements**: pick a Pauli string `P ∈ {I,X,Z}^r`
with probability `|d_P|/D`, measure every qubit in the `X` basis (if `P_k = X`) or the `Z` basis,
and accept iff the measured eigenvalue `(−1)^{Σ_{k : P_k ≠ I} o_k}` of `P` has the sign opposite
to `d_P`. The acceptance probability on `ρ`. -/
def energyTestAcc {r : ℕ} (H : Matrix (Bits r) (Bits r) ℂ) (ρ : Matrix (Bits r) (Bits r) ℂ) : ℝ :=
  ∑ P : Fin r → Pauli1, if ∃ k, P k = .Y then 0 else
    (‖pauliCoeff H P‖ / pauliWeight H) * ∑ o : Bits r,
      (if (if (Finset.univ.filter fun k => P k ≠ .I ∧ o k = true).card % 2 = 0 then (1 : ℝ) else -1) *
          (pauliCoeff H P).re < 0
        then ((basisChange P * ρ * (basisChange P)ᴴ) o o).re else 0)

end QCatCVQC


