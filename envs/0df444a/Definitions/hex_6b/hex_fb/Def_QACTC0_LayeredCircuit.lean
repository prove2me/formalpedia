-- Prove2me | Definitions.hex_6b.hex_fb.Def_QACTC0_LayeredCircuit
-- name    : QACTC0_LayeredCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:23.891268+00:00
-- url     : https://prove2.me/theorems/6bfbeee7-cbff-5584-ab08-6f92db4e86fb
-- title:
--   QTC and $\mathrm{QNC}_{\mathrm{wf}}$ gate sets; $\mathsf{BQTC}^0$, $\mathsf{EQTC}^0$, $\mathsf{BQNC}^0_{\mathrm{wf}}$, $\mathsf{EQNC}^0_{\mathrm{wf}}$; exact nekomata preparation
-- statement:
--   General quantum circuits of §2 (pp. 9–10). A circuit is a product $M_d\cdots M_1$ of layers, each a product of gates on disjoint sets of qubits; depth $d$, size = gates + qubits; gate set $S$ if every gate is in $S$.
--
--   * QTC gates: arbitrary one- and two-qubit unitaries and the quantum threshold gates $U_{\mathrm{Th}_{\ge k}}:|y\rangle|b\rangle\mapsto|y\rangle|b\oplus\mathrm{Th}_{\ge k}(y)\rangle$, $k\ge0$, of any arity.
--   * $\mathrm{QNC}_{\mathrm{wf}}$ gates: arbitrary one- and two-qubit unitaries and fanout gates $F_n:|b\rangle|x\rangle\mapsto|b\rangle|x\oplus b^n\rangle$, $n\ge1$.
--   * $\mathsf{BQTC}^0$ / $\mathsf{EQTC}^0$ (resp. $\mathsf{BQNC}^0_{\mathrm{wf}}$ / $\mathsf{EQNC}^0_{\mathrm{wf}}$): languages decided with error at most $1/3$ / zero error by constant-depth polynomial-size QTC (resp. $\mathrm{QNC}_{\mathrm{wf}}$) circuits, from the input and $|0\rangle$ ancillas, measuring one output qubit.
--   * An operator $M$ **exactly prepares an $n$-qubit nekomata** if $M|0\cdots0\rangle$ equals, up to a global phase, $\frac1{\sqrt2}(|0^n\rangle|\eta_0\rangle+|1^n\rangle|\eta_1\rangle)$ on some $n$ target qubits, with unit $\eta_0,\eta_1$ on the other qubits (p. 10).
--
--   **Formalization Note** Circuits are the published layered circuits `DepthOptQC.Synth.LayeredCircuit` over a gate set of `QAlgorithms.Gate`s (gates on injective wire tuples, disjoint within a layer; depth = number of layers); the published size counts gates, and the classes add the number of qubits, as on p. 9. Threshold gates have their target as last wire and fanout gates their control as wire $0$; the placement of a gate on wires is free. Exact preparation is written as $|\langle\nu|M|0\cdots0\rangle|^2\ge1$ for a unit nekomata $\nu$ (the published `GeoQAC.nekoVec`), as in the published `GeoQAC.IsNekomataApprox 1`.
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, §2, pp. 9–10

import Mathlib
import Definitions.hex_54.hex_c4.Def_GeoQAC_QACCircuit
import Definitions.hex_df.hex_a2.Def_GeoQAC_IsNekomataApprox
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_02.hex_60.Def_DepthOptQC_Synth_LayeredCircuit
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb

/-!
# QTC and QNC_wf gate sets, their circuit classes, and exact nekomata preparation

Grier, Morris, Wu, arXiv:2601.03243v1, §2, p. 9: "A quantum circuit `C` is a product of quantum
gates. We say `C` has depth `d` if `C = M_d M_{d−1} ⋯ M_1` where each `M_i` is a product of gates
operating on disjoint sets of qubits. The size of `C` is the total number of gates in `C` and qubits
that `C` operates on. Let `S` be a subset of unitaries. We say `C` has gate set `S` if every gate of
`C` belongs to `S`." p. 9: the fanout gate `F_n : |b⟩|x_1, …, x_n⟩ → |b⟩|x_1 ⊕ b, …, x_n ⊕ b⟩` and
`U_f : |x⟩|b⟩ → |x⟩|b ⊕ f(x)⟩`. p. 10: "We say `C` is a QNC_wf circuit if it uses single- and
two-qubit gates, as well as fanout gates `(F_n)_{n≥1}`. EQNC⁰_wf (resp., BQNC⁰_wf) correspond to
languages that can be decided with zero error (resp., 1/3 error) by constant-depth
polynomial-size QNC_wf circuits. We say `C` is a QTC circuit if it uses single- and two-qubit
gates, as well as quantum threshold gates `(U_{Th≥k})_{k≥0}`. EQTC⁰ (resp., BQTC⁰) …" p. 10: an
`n`-qubit nekomata is, up to the order of the qubits, `(|0^n⟩|φ_0⟩ + |1^n⟩|φ_1⟩)/√2`.

**Formalization Note.**
* Circuits are the published layered circuits `DepthOptQC.Synth.LayeredCircuit S q` over a gate
  set `S` (`QAlgorithms.Gate`: an arity and a matrix; each gate placed on an injective tuple of
  wires; the gates of a layer on pairwise disjoint wires; depth = number of layers; `unitary` =
  product of the embedded gates, first layer first). The published `size` counts gates; the paper's
  size adds the `q` qubits.
* Gate sets: `smallGates` = every unitary on one or two qubits; `thresholdGate a k` = `U_{Th≥k}` on
  `a` input wires and the target as last wire (`a ≥ 0`, `k ≥ 0`); `fanoutGate a` = `F_a` with the
  control as wire `0` and `a ≥ 1` targets. The placement of a gate on its wires is free, so the
  target / control can be any qubit. Threshold and fanout gates are permutation matrices.
* Classes (p. 10): constant depth `d`, size (gates + qubits) at most `k(n+1)^k`, inputs at an
  injective placement, `|0⟩` ancillas, one output qubit; bounded error = success `≥ 2/3` on every
  input, zero error = success `1`.
* Exact nekomata preparation mirrors the published `GeoQAC.IsNekomataApprox 1`:
  `|⟨ν| M |0…0⟩|² ≥ 1` for a unit nekomata `ν = GeoQAC.nekoVec tgt η₀ η₁` with unit `η₀, η₁` on the
  qubits outside the targets `tgt` (the free placement is the paper's "up to changing ordering").
-/

namespace QACTC0

open GeoQAC Matrix QAlgorithms DepthOptQC.Synth
open DHRUniq (IsUnitVec)

/-- The permutation matrix of a map `σ` on configurations: column `y` is `|σ y⟩`. -/
def permOp {ι : Type} [DecidableEq ι] (σ : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

/-- One- and two-qubit gates: every unitary on one or two qubits (p. 10). -/
def smallGates : Set Gate :=
  {g | 1 ≤ g.arity ∧ g.arity ≤ 2 ∧ g.IsUnitary}

/-- The quantum threshold gate `U_{Th≥k}` on `a` input wires `0, …, a−1` and the target wire `a`
(pp. 9–10): `|y⟩|b⟩ ↦ |y⟩|b ⊕ Th_{≥k}(y)⟩`. -/
def thresholdGate (a k : ℕ) : Gate :=
  ⟨a + 1, permOp (fun y : Fin (a + 1) → Bool => Function.update y (Fin.last a)
    (xor (y (Fin.last a)) (decide (k ≤ (Finset.univ.filter fun i : Fin a => y i.castSucc = true).card))))⟩

/-- The fanout gate `F_a` with control wire `0` and target wires `1, …, a` (p. 9):
`|b⟩|x⟩ ↦ |b⟩|x ⊕ b^a⟩`. -/
def fanoutGate (a : ℕ) : Gate :=
  ⟨a + 1, permOp (fun y : Fin (a + 1) → Bool => fun u => if u = 0 then y 0 else xor (y u) (y 0))⟩

/-- The QTC gate set: one- and two-qubit unitaries and the quantum threshold gates
`(U_{Th≥k})_{k≥0}` of any arity (p. 10). -/
def qtcGates : Set Gate :=
  smallGates ∪ {g | ∃ a k : ℕ, g = thresholdGate a k}

/-- The QNC_wf gate set: one- and two-qubit unitaries and the fanout gates `(F_a)_{a≥1}` (p. 10). -/
def qncwfGates : Set Gate :=
  smallGates ∪ {g | ∃ a : ℕ, 1 ≤ a ∧ g = fanoutGate a}

/-- Bounded-error decision by constant-depth polynomial-size layered circuits over `S`. -/
def InBLayered (S : Set Gate) (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d k : ℕ, ∀ n : ℕ, ∃ (q : ℕ) (C : LayeredCircuit S q) (inp : Fin n ↪ Fin q) (out : Fin q),
    C.depth ≤ d ∧ C.size + q ≤ k * (n + 1) ^ k ∧
    ∀ x : Fin n → Bool, 2 / 3 ≤ probOut C.unitary out (inState inp x) (L n x)

/-- Zero-error decision by constant-depth polynomial-size layered circuits over `S`. -/
def InELayered (S : Set Gate) (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d k : ℕ, ∀ n : ℕ, ∃ (q : ℕ) (C : LayeredCircuit S q) (inp : Fin n ↪ Fin q) (out : Fin q),
    C.depth ≤ d ∧ C.size + q ≤ k * (n + 1) ^ k ∧
    ∀ x : Fin n → Bool, probOut C.unitary out (inState inp x) (L n x) = 1

/-- `BQTC⁰` (p. 10). -/
def InBQTC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InBLayered qtcGates L

/-- `EQTC⁰` (p. 10). -/
def InEQTC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InELayered qtcGates L

/-- `BQNC⁰_wf` (p. 10). -/
def InBQNC0wf (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InBLayered qncwfGates L

/-- `EQNC⁰_wf` (p. 10). -/
def InEQNC0wf (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop := InELayered qncwfGates L

/-- The operator `M` exactly prepares an `n`-nekomata on the targets `tgt` from `|0…0⟩` (p. 10):
`|⟨ν| M |0…0⟩|² ≥ 1` for a unit nekomata `ν` (as in the published `GeoQAC.IsNekomataApprox 1`). -/
def PreparesNekomata {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (M : Matrix (V → Bool) (V → Bool) ℂ) (tgt : Fin n ↪ V) : Prop :=
  ∃ η₀ η₁ : ({v : V // ∀ i, tgt i ≠ v} → Bool) → ℂ,
    IsUnitVec η₀ ∧ IsUnitVec η₁ ∧ IsUnitVec (nekoVec tgt η₀ η₁) ∧
    1 ≤ ‖∑ y, star (nekoVec tgt η₀ η₁ y) * (M *ᵥ basisVec (fun _ : V => false)) y‖ ^ 2

end QACTC0


