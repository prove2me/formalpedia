-- Prove2me | Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford
-- name    : IntrinsicCutCost_Clifford
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:20.085616+00:00
-- url     : https://prove2.me/theorems/b3188a17-37d0-5c99-93e1-181c49870c33
-- title:
--   Clifford subclass, DBT measurement model, grid graphs and bounded-range patches
-- statement:
--   The **Clifford subclass** (Definition 2.3) uses preparations of $|0\rangle$ and $|+\rangle$, Clifford unitaries (unitaries mapping Pauli operators to Pauli operators under conjugation; classically controlled Pauli corrections are among them), and Pauli measurements. The **DBT v1 model** (Sections 2.1-2.2 of Delfosse–Beverland–Tremblay, arXiv:2109.14599v1, as used in Theorem 5.1) further requires that ancillas start in $|0\rangle$ or $|+\rangle$ and are returned to these states, that no data qubit is measured individually, and that every reported syndrome bit is a parity of measurement outcomes. The grid compiler of Theorem 7.2 uses Clifford two-qubit gates and one-qubit Clifford gates, Pauli measurements and resets.
--
--   The **full nearest-neighbour $a\times b$ grid** has all sites $\{0,\dots,a-1\}\times\{0,\dots,b-1\}$ and all edges between sites at distance one. A hardware graph on the $m\times m$ square patch has **range at most $b$** when every edge joins sites at Chebyshev distance at most $b$ (edges may be missing).
--
--   **Formalization Note** "Returned to these states" is the factorization of every trajectory's output as (data operator) $\otimes$ (initial ancilla state); "no individual data measurement" means a one-qubit primitive at a data site has a single outcome; parities are $\mathbb F_2$-linear functions of the outcome bits of the two-outcome primitives on the trajectory.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Definition 2.3, p. 13; Theorem 5.1 part 3, p. 24; Appendix C.3, pp. 50-51; Corollary 7.1, p. 29; Theorem 7.2, pp. 29-30

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

/-!
Restricted circuit classes used for comparison (Chu, arXiv:2609.39705v2, Definition 2.3, p. 13)
and the square-grid hardware graphs of Sections 5 and 7.

* `IsCliffordCircuit`: every primitive is a Clifford unitary, a Pauli measurement, or a
  preparation of `|0⟩`/`|+⟩` (classically controlled Pauli corrections are Clifford unitaries
  chosen adaptively).
* The DBT v1 model of Delfosse–Beverland–Tremblay (arXiv:2109.14599v1, Sections 2.1-2.2) as used
  in Theorem 5.1: ancillas start in `|0⟩` or `|+⟩` and are returned to these states, no data
  qubit is measured individually, and every reported syndrome bit is a parity of measurement
  outcomes.
-/

noncomputable section

namespace IntrinsicCutCost

open Matrix

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

namespace HwCircuit

/-- Clifford subclass (Definition 2.3): every primitive is a Clifford unitary, a Pauli
measurement, or a preparation of `|0⟩` or `|+⟩`. -/
def IsCliffordCircuit (c : HwCircuit G pos R) : Prop :=
  c.AllPrims fun p => p.IsCliffordUnitary ∨ p.IsPauliMeas ∨ p.IsPrep

/-- Ancillas start in the pure states `|0⟩` or `|+⟩`. -/
def AncInZeroPlus (c : HwCircuit G pos R) : Prop :=
  ∀ w, ∀ k, c.ancVec w k = QOp.ket0 ∨ c.ancVec w k = QOp.ketPlus

/-- Every ancilla is single-term (pure) initially. -/
def AncPure (c : HwCircuit G pos R) : Prop := ∀ w, c.ancK w = 1

/-- At the end of every trajectory of the tree, every ancilla is back in its initial pure state:
the output on the whole register factorizes as (data operator) ⊗ (initial ancilla state). -/
def ReturnsAncillas (c : HwCircuit G pos R) : Prop :=
  ∀ (k : (w : Anc pos) → Fin (c.ancK w)) (t : c.tree.Traj),
    ∃ M : Matrix (D → Fin 2) (D → Fin 2) ℂ, ∀ (X : V → Fin 2) (y : D → Fin 2),
      (∑ a : Anc pos → Fin 2, c.tree.op t X (fullCfg pos y a) * ∏ w, c.ancVec w (k w) (a w)) =
        M (fun q => X (pos q)) y * ∏ w : Anc pos, c.ancVec w (k w) (X w.1)

/-- No data qubit is measured individually: a one-qubit primitive at a data site has a single
outcome. -/
def NoDataMeasurement (c : HwCircuit G pos R) : Prop :=
  c.AllPrims fun p => p.sites.card = 1 → (∃ q, pos q ∈ p.sites) → p.nOut ≤ 1

/-- Every reported syndrome bit is a parity (an `𝔽₂`-linear function) of the measurement
outcome bits of the trajectory. -/
def ReportsParities {r : ℕ} (c : HwCircuit G pos (Fin r → ZMod 2)) : Prop :=
  ∃ (N : ℕ) (A : Matrix (Fin r) (Fin N) (ZMod 2)), ∀ t : c.tree.Traj,
    (c.tree.outcomeBits t).length = N ∧
      c.tree.report t = A.mulVec (fun i => (c.tree.outcomeBits t).getD i 0)

/-- The DBT v1 Clifford measurement model used in Theorem 5.1 (Definition 2.3 and
[DBT21, Sections 2.1-2.2]). -/
def IsDBTCircuit {r : ℕ} (c : HwCircuit G pos (Fin r → ZMod 2)) : Prop :=
  c.IsCliffordCircuit ∧ c.AncPure ∧ c.AncInZeroPlus ∧ c.ReturnsAncillas ∧
    c.NoDataMeasurement ∧ c.ReportsParities

end HwCircuit

/-- The gate set of the grid compiler of Theorem 7.2: two-qubit primitives are Clifford
unitaries, one-qubit primitives are Clifford unitaries (including classically controlled Pauli
corrections), Pauli measurements or resets to `|0⟩`/`|+⟩`. -/
def CompilerGates {X : Type} [DecidableEq X] (p : QOp X) : Prop :=
  (p.IsTwoQubit → p.IsCliffordUnitary) ∧
    (p.sites.card = 1 → p.IsCliffordUnitary ∨ p.IsPauliMeas ∨ p.IsPrep)

/-- The full nearest-neighbour `a × b` grid graph (`a` rows, `b` columns). -/
def gridGraph (a b : ℕ) : SimpleGraph (Fin a × Fin b) :=
  (SimpleGraph.pathGraph a).boxProd (SimpleGraph.pathGraph b)

/-- Chebyshev distance on grid sites. -/
def chebDist {m : ℕ} (u v : Fin m × Fin m) : ℕ :=
  max (Int.natAbs ((u.1 : ℤ) - v.1)) (Int.natAbs ((u.2 : ℤ) - v.2))

/-- A hardware graph on the `m × m` square patch whose edges join sites at Chebyshev distance at
most `b` (edges may be missing). -/
def RangeLE {m : ℕ} (G : SimpleGraph (Fin m × Fin m)) (b : ℕ) : Prop :=
  ∀ u v, G.Adj u v → chebDist u v ≤ b

end IntrinsicCutCost

end


