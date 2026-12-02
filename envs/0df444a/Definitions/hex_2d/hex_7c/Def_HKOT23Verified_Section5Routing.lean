-- Prove2me | Definitions.hex_2d.hex_7c.Def_HKOT23Verified_Section5Routing
-- name    : HKOT23Verified_Section5Routing
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:15.899005+00:00
-- url     : https://prove2.me/theorems/2d7c6dd6-1eb3-5c5b-b7c2-8681716033a5
-- statement:
--   For distinct wires $i,j$ of an $m$-qubit register, define the two-qubit SWAP application on those wires and the corresponding permutation of two-bit basis states. The definitions fix the routing operation used to move gates while keeping the register size unchanged.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: Section5Routing.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

/-! Explicit swap circuits for the outcome-dependent compaction in Theorem 5.4. -/

 theorem _root_.HKOT23UploadPrivate.Section5Routing.section5_routing_permutation_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) :
    (fun y z => if y=e z then (1:ℂ) else 0) ∈ Matrix.unitaryGroup α ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext y z
  change (∑ u : α, (if y=e u then (1:ℂ) else 0)*
    star (if z=e u then (1:ℂ) else 0)) = if y=z then 1 else 0
  rw [Finset.sum_eq_single (e.symm y)]
  · simp [eq_comm]
  · intro u hu hne
    have hh : y ≠ e u := by
      intro h
      exact hne (by rw [h,e.symm_apply_apply])
    rw [if_neg hh,zero_mul]
  · simp





def section5_swap_two : Equiv.Perm (Qubits 2) where
  toFun z := ![z 1,z 0]
  invFun z := ![z 1,z 0]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp

noncomputable def section5_swap_gate {m : ℕ} (i j : Fin m) (h : i ≠ j) : GateApp gates12 m where
  gate := ⟨2,fun y z => if y=section5_swap_two z then 1 else 0⟩
  mem := ⟨HKOT23UploadPrivate.Section5Routing.section5_routing_permutation_unitary section5_swap_two,by norm_num,by norm_num⟩
  wires := ⟨Fin.cons i (fun _ : Fin 1 => j), Fin.cons_injective_iff.mpr
    ⟨by rintro ⟨a,ha⟩; exact h ha.symm,fun _ _ _ => Subsingleton.elim _ _⟩⟩

























end


