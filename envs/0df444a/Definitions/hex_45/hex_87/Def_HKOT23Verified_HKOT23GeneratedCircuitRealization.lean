-- Prove2me | Definitions.hex_45.hex_87.Def_HKOT23Verified_HKOT23GeneratedCircuitRealization
-- name    : HKOT23Verified_HKOT23GeneratedCircuitRealization
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:40:27.461421+00:00
-- url     : https://prove2.me/theorems/45871bea-5cdd-59c3-8c62-119087c1474a
-- statement:
--   For a $b$-qubit circuit over the one- and two-qubit gate set, the adjoint circuit reverses its list and takes the adjoint of each gate. Its unitary is proved to be the adjoint of the original circuit unitary. This bundle then defines the subgroup consisting of unitaries exactly realized by some finite circuit on those same $b$ wires. Products are realized by circuit concatenation and inverses by adjoint circuits. No circuit-size bound is claimed.
-- source:
--   Barenco et al., Elementary gates for quantum computation, exact universality and Lemma 7.5: https://arxiv.org/pdf/quant-ph/9503016. Source-aligned local formalization supporting HKOT23 Appendix C.

import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms QuantumLTF.Membership Thm49Primitives

namespace HKOT23.BHH

def smallGateCircuitAdjoint {b : ℕ} (c : Circuit gates12 b) : Circuit gates12 b :=
  (c.map Thm49Primitives.GateApp.adj).reverse

theorem smallGateCircuitAdjoint_unitary {b : ℕ} (c : Circuit gates12 b) :
    (smallGateCircuitAdjoint c).unitary=star c.unitary := by
  induction c with
  | nil => simp [smallGateCircuitAdjoint,Circuit.unitary]
  | cons g c ih =>
    simp only [smallGateCircuitAdjoint,List.map_cons,List.reverse_cons] at ih ⊢
    rw [circuit_unitary_append,circuit_unitary_cons,circuit_unitary_nil,one_mul,
      circuit_unitary_cons,star_mul,ih]
    simp only [Thm49Primitives.GateApp.adj,embedOp_star]

noncomputable def circuitRealizableSubgroup (b : ℕ) : Subgroup (Matrix.unitaryGroup (Qubits b) ℂ) where
  carrier := {U | ∃ c : Circuit gates12 b,c.unitary=U.val}
  one_mem' := ⟨[],by simp [Circuit.unitary]⟩
  mul_mem' := by
    rintro U V ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨d++c,?_⟩
    rw [circuit_unitary_append,hc,hd]
    rfl
  inv_mem' := by
    rintro U ⟨c,hc⟩
    refine ⟨smallGateCircuitAdjoint c,?_⟩
    rw [smallGateCircuitAdjoint_unitary,hc]
    rfl



end HKOT23.BHH

end


