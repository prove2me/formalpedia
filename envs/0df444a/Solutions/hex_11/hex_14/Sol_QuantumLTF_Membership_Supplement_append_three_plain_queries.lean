-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.append_three_plain_queries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:11:51.851881+00:00
-- url     : https://prove2.me/submissions/b144d415-94fe-47f3-9f82-cb68d67a4e72

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Matrix

private def query {S : Set Gate} {m q : ℕ} (e : Fin q ↪ Fin m) :
    OracleStep S (fun _ : Fin 1 => q) m :=
  .query 0 false none e (by simp)

theorem solution {S : Set Gate} {m q : ℕ}
    (C : Circuit S m) (e : Fin 3 → Fin q ↪ Fin m) :
    ∃ V : OracleCircuit S (fun _ : Fin 1 => q) m,
      Uncontrolled V ∧ ForwardOnly V ∧ V.queryCount 0 = 3 ∧ V.gateCount = C.size ∧
      ∀ U : Matrix (Qubits q) (Qubits q) ℂ,
        V.unitary (fun _ => U) =
          embedOp U (e 2) * embedOp U (e 1) * embedOp U (e 0) * C.unitary := by
  let V : OracleCircuit S (fun _ : Fin 1 => q) m :=
    C.map OracleStep.gate ++ [query (e 0),query (e 1),query (e 2)]
  have hmap (U : Matrix (Qubits q) (Qubits q) ℂ) :
      (C.map (OracleStep.gate (a := fun _ : Fin 1 => q))).map (OracleStep.mat (fun _ => U)) =
        C.map (fun g => embedOp g.gate.mat g.wires) := by
    simp [List.map_map, Function.comp_def, OracleStep.mat]
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro step hs
    simp only [V,List.mem_append,List.mem_map,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with ⟨g,_,rfl⟩ | (rfl | rfl | rfl) <;> trivial
  · intro step hs
    simp only [V,List.mem_append,List.mem_map,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with ⟨g,_,rfl⟩ | (rfl | rfl | rfl) <;> trivial
  · simp [V,OracleCircuit.queryCount,query,OracleStep.IsQueryTo,List.countP_map,Function.comp_def]
  · simp [V,OracleCircuit.gateCount,query,Circuit.size,List.countP_map,Function.comp_def]
  · intro U
    simp only [V, OracleCircuit.unitary, List.map_append, hmap U, List.map_cons, List.map_nil,
      List.reverse_append, List.prod_append]
    simp [query,OracleStep.mat,Circuit.unitary,mul_assoc]
