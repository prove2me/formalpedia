-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.prepend_qex_to_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:08:32.010104+00:00
-- url     : https://prove2.me/submissions/479ea291-078c-486a-89fd-a27d9cb856d3

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
theorem solution
    (n q a : ℕ) (V : Circuit gates12 (n*q+1+a)) :
    ∃ c : OracleCircuit gates12 (fun _ : Fin 1 => n*q+1) (n*q+1+a),
      Uncontrolled c ∧ ForwardOnly c ∧ c.queryCount 0 = 1 ∧ c.gateCount = V.size ∧
      ∀ (w : EuclideanSpace ℝ (Fin n)) (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ),
        IsQEX (q := q) w U →
        act (c.unitary fun _ => U) (zeroKet (n*q+1+a)) =
          act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+1+a) =>
            if ∀ i : Fin (n*q+1+a), i ∉ Set.range (Fin.castAddEmb a : Fin (n*q+1) ↪ Fin (n*q+1+a)) →
                z i = false
            then qexKet (q := q) w (z ∘ Fin.castAddEmb a) else 0) := by
  let wires : Fin (n*q+1) ↪ Fin (n*q+1+a) := Fin.castAddEmb a
  let init : OracleStep gates12 (fun _ : Fin 1 => n*q+1) (n*q+1+a) :=
    .query 0 false none wires (by simp)
  let c : OracleCircuit gates12 (fun _ : Fin 1 => n*q+1) (n*q+1+a) :=
    init :: V.map OracleStep.gate
  have hcU : Uncontrolled c := by
    intro st hs
    rcases List.mem_cons.mp hs with h | h
    · subst st
      rfl
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
      trivial
  have hcF : ForwardOnly c := by
    intro st hs
    rcases List.mem_cons.mp hs with h | h
    · subst st
      rfl
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
      trivial
  have countG (gs : Circuit gates12 (n*q+1+a)) :
      OracleCircuit.gateCount (gs.map (OracleStep.gate (a := fun _ : Fin 1 => n*q+1))) = gs.size := by
    induction gs with
    | nil => rfl
    | cons hd tl ih =>
      simpa [OracleCircuit.gateCount, Circuit.size, List.countP_cons] using congrArg (· + 1) ih
  have countQ (gs : Circuit gates12 (n*q+1+a)) :
      OracleCircuit.queryCount (gs.map (OracleStep.gate (a := fun _ : Fin 1 => n*q+1))) 0 = 0 := by
    induction gs with
    | nil => rfl
    | cons hd tl ih =>
      simpa [OracleCircuit.queryCount, OracleStep.IsQueryTo, List.countP_cons] using ih
  refine ⟨c, hcU, hcF, ?_, ?_, ?_⟩
  · have h := countQ V
    simpa [c, init, OracleCircuit.queryCount, OracleStep.IsQueryTo, List.countP_cons] using congrArg (· + 1) h
  · simpa [c, init, OracleCircuit.gateCount, List.countP_cons] using countG V
  intro w U hU
  have hu : c.unitary (fun _ => U) = V.unitary * embedOp U wires := by
    simp [c, init, OracleCircuit.unitary, Circuit.unitary, List.map_map, Function.comp_def,
      OracleStep.mat]
  rw [hu]
  have hmul :
      act (V.unitary * embedOp U wires) (zeroKet (n*q+1+a)) =
        act V.unitary (act (embedOp U wires) (zeroKet (n*q+1+a))) :=
    congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec _ _ _).symm
  rw [hmul]
  congr 1
  ext z
  have hcol : (embedOp U wires).mulVec (WithLp.ofLp (zeroKet (n*q+1+a))) =
      (embedOp U wires).col (fun _ => false) := by
    change (embedOp U wires).mulVec (Pi.single (fun _ => false) 1) = _
    exact Matrix.mulVec_single_one _ _
  have hqex (x : Qubits (n*q+1)) : U x (fun _ => false) = qexKet w x := by
    have hu := hU.2
    rw [Matrix.mulVec_single_one] at hu
    exact congrFun hu x
  change ((embedOp U wires).mulVec (WithLp.ofLp (zeroKet (n*q+1+a)))) z = _
  rw [hcol]
  change (if ∀ i : Fin (n*q+1+a), i ∉ Set.range wires → z i = false
    then U (z ∘ wires) (fun _ => false) else 0) = _
  rw [hqex]
