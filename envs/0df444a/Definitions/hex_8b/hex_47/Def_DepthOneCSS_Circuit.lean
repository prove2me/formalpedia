-- Prove2me | Definitions.hex_8b.hex_47.Def_DepthOneCSS_Circuit
-- name    : DepthOneCSS_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:37.828474+00:00
-- url     : https://prove2.me/theorems/8b47d5dd-f4c9-5fe3-bc40-bb467eb24b2b
-- title:
--   Native gates, layers, constant-depth circuits, connected components of gate supports
-- statement:
--   A native gate is an arbitrary operator on the qubits of its support (unitary when required); a layer is a list of gates (product of their operators, which act as $U\otimes I$); a circuit of $\Delta$ layers applies layer $0$ first. It is well formed of width $\ell$ when in each layer the gates are unitary, act on at most $\ell$ qubits and have pairwise disjoint supports. Two qubits are adjacent when some gate acts on both; the **connected components** of this graph are the supports of the merged gates, and $\ell_{\mathrm{eff}}$ is the largest component size. A faulty gate replaces one gate of one layer by another gate on the same support.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. II p. 3; Appendix A 4 p. 17

import Mathlib
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators

set_option autoImplicit false

/-!
Native gates, layers and constant-depth circuits (Dua, Holmes, Gullans, Albert,
arXiv:2610.06730v1, Sec. II, p. 3; Appendix A 4, p. 17).

A native gate of width `ℓ` is an arbitrary unitary on its `ℓ` qubits. A layer is a list of gates
with pairwise disjoint supports; a circuit of `Δ` layers is a family of `Δ` layers, applied in
the order `0, 1, …, Δ - 1`. The gate supports of all layers define a graph on the qubits (two
qubits adjacent when some gate acts on both); its connected components are the supports of the
merged gates.
-/

namespace DepthOneCSS

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A native gate: an arbitrary operator `U` on the qubits of its support `supp`
(unitarity is the predicate `IsUnitaryGate`). -/
structure NGate (ι : Type*) where
  /-- The qubits the gate acts on. -/
  supp : Finset ι
  /-- The gate on these qubits. -/
  U : Matrix ({i // i ∈ supp} → ZMod 2) ({i // i ∈ supp} → ZMod 2) ℂ

/-- The gate is unitary. -/
def NGate.IsUnitaryGate (g : NGate ι) : Prop := g.U ∈ Matrix.unitaryGroup _ ℂ

/-- The gate as an operator on all qubits, `U ⊗ I`. -/
def NGate.op (g : NGate ι) : Op ι :=
  Matrix.of fun x y =>
    if (∀ i, i ∉ g.supp → x i = y i) then g.U (fun i => x i.1) (fun i => y i.1) else 0

/-- A layer: a list of gates (applied simultaneously; their product). -/
abbrev NLayer (ι : Type*) := List (NGate ι)

/-- The operator of a layer. -/
def layerOp (L : NLayer ι) : Op ι := (L.map NGate.op).prod

/-- A circuit of `Δ` layers. -/
abbrev NCircuit (ι : Type*) (Δ : ℕ) := Fin Δ → NLayer ι

/-- The operator of a circuit: layer `0` acts first. -/
def circuitOp {Δ : ℕ} (C : NCircuit ι Δ) : Op ι :=
  (List.ofFn fun t => layerOp (C t)).reverse.prod

/-- A well-formed circuit of width at most `ℓ`: in every layer the gates are unitary, act on at
most `ℓ` qubits each, and have pairwise disjoint supports. -/
def NCircuit.IsWellFormed {Δ : ℕ} (C : NCircuit ι Δ) (ℓ : ℕ) : Prop :=
  ∀ t, (∀ g ∈ C t, g.IsUnitaryGate ∧ g.supp.card ≤ ℓ) ∧
    (C t).Pairwise fun g h => Disjoint g.supp h.supp

/-- The graph on the qubits in which two distinct qubits are adjacent when some gate of the
circuit acts on both. -/
def supportGraph {Δ : ℕ} (C : NCircuit ι Δ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => ∃ t, ∃ g ∈ C t, i ∈ g.supp ∧ j ∈ g.supp

/-- The connected component of qubit `i` in the union of the gate supports (the support of the
merged gate containing `i`). -/
noncomputable def componentOf {Δ : ℕ} (C : NCircuit ι Δ) (i : ι) : Finset ι :=
  open Classical in univ.filter fun j => (supportGraph C).Reachable i j

/-- `ℓ_eff`: the size of the largest connected component. -/
noncomputable def effWidth {Δ : ℕ} (C : NCircuit ι Δ) : ℕ :=
  univ.sup fun i => (componentOf C i).card

/-- The circuit with gate number `k` of layer `t` replaced by the (faulty) gate `g'`. -/
def NCircuit.replaceGate {Δ : ℕ} (C : NCircuit ι Δ) (t : Fin Δ) (k : ℕ) (g' : NGate ι) :
    NCircuit ι Δ :=
  Function.update C t ((C t).set k g')

end DepthOneCSS


