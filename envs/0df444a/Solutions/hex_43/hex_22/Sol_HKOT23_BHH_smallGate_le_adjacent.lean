-- Prove2me | solution 1 for HKOT23.BHH.smallGate_le_adjacent
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:55.08229+00:00
-- url     : https://prove2.me/submissions/0ae94e30-516b-4bab-a03e-c145ccc0abc1

import Definitions.hex_d6.hex_94.Def_HKOT23Verified_HKOT23AdjacentQubitGeneration
import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_23.hex_3b.Def_HKOT23Verified_HKOT23WireConjugation
import Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_b0.hex_4b.Def_Section5Verified_Section5Routing
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_77.hex_54.Thm_HKOT23_BHH_registerEmbedding_conjugate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_ff.hex_bf.Thm_section5_swap_gate_action
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH



theorem basisPermutationHom_entry {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    (basisPermutationHom σ).val x y=if x=σ y then 1 else 0 := by
  classical
  simp [basisPermutationHom,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,
    PEquiv.toMatrix,Equiv.eq_symm_apply,eq_comm]















end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH



theorem matrix_eq_basisPermutation_of_kets {b : ℕ}
    (A : Matrix (Qubits b) (Qubits b) ℂ) (σ : Equiv.Perm (Qubits b))
    (h : ∀ x,act A (ket x)=ket (σ x)) : A=(basisPermutationHom σ).val := by
  classical
  ext x y
  have he := congrArg (fun v => v x) (h y)
  change (A*ᵥ(Pi.single y (1:ℂ))) x=((Pi.single (σ y) (1:ℂ)) : Qubits b → ℂ) x at he
  rw [Matrix.mulVec_single] at he
  simpa [basisPermutationHom_entry,Pi.single_apply,eq_comm] using he



theorem wirePermutation_apply {b : ℕ} (σ : Equiv.Perm (Fin b)) (x : Qubits b) :
    wirePermutation σ x=x ∘ σ.symm := rfl



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH



theorem adjacent_qubit_gate_mem {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (U : Matrix.unitaryGroup (Qubits 2) ℂ) :
    registerEmbeddingHom (adjacentWires hb edge) U ∈ adjacentQubitGeneratedGroup hb :=
  Subgroup.subset_closure ⟨(edge,U),rfl⟩

theorem adjacent_wire_swap_mem (n : ℕ) (i : Fin (n+1)) :
    basisPermutationHom (wirePermutation (Equiv.swap i.castSucc i.succ)) ∈
      adjacentQubitGeneratedGroup (b := n+2) (by omega) := by
  classical
  have hij : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  let g := section5_swap_gate i.castSucc i.succ hij
  have hw : g.wires=adjacentWires (b := n+2) (by omega) i := by
    ext j
    fin_cases j <;> simp [g,section5_swap_gate,adjacentWires]
  have he : embedOp g.gate.mat g.wires=
      (basisPermutationHom (wirePermutation (Equiv.swap i.castSucc i.succ))).val := by
    apply matrix_eq_basisPermutation_of_kets
    intro x
    simpa only [wirePermutation_apply,Equiv.symm_swap] using
      section5_swap_gate_action i.castSucc i.succ hij x
  have hh : registerEmbeddingHom g.wires ⟨g.gate.mat,g.mem.1⟩=
      basisPermutationHom (wirePermutation (Equiv.swap i.castSucc i.succ)) := Subtype.ext he
  rw [← hh,hw]
  exact adjacent_qubit_gate_mem _ _ _

theorem adjacent_wirePermutation_mem (n : ℕ) (σ : Equiv.Perm (Fin (n+2))) :
    basisPermutationHom (wirePermutation σ) ∈
      adjacentQubitGeneratedGroup (b := n+2) (by omega) := by
  classical
  let L := (adjacentQubitGeneratedGroup (b := n+2) (by omega)).comap
    (basisPermutationHom.comp (wirePermutationHom (n+2)))
  have hle : Submonoid.closure (Set.range (fun i : Fin (n+1) =>
      Equiv.swap i.castSucc i.succ)) ≤ L.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact adjacent_wire_swap_mem n i
  have hm : σ ∈ Submonoid.closure (Set.range (fun i : Fin (n+1) =>
      Equiv.swap i.castSucc i.succ)) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  exact hle hm





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH



theorem registerEmbeddingHom_trans {k m n : ℕ}
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n)
    (U : Matrix.unitaryGroup (Qubits k) ℂ) :
    registerEmbeddingHom w (registerEmbeddingHom u U)=registerEmbeddingHom (u.trans w) U := by
  exact Subtype.ext (Thm49Primitives.embedOp_embedOp U.val u w)











end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (n : ℕ) : HKOT23.BHH.smallGateGeneratedGroup (n+2) ≤
    HKOT23.BHH.adjacentQubitGeneratedGroup (b := n+2) (by omega) := by
  classical
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k,_,hk2,U,w,rfl⟩
  let w₂ := HKOT23.BHH.adjacentWires (b := n+2) (by omega) ⟨0,by omega⟩
  let u : Fin k ↪ Fin 2 := Fin.castLEEmb hk2
  let w₀ := u.trans w₂
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair w₀ w w₀.injective w.injective
  have hw : w₀.trans σ.toEmbedding=w := by
    apply Function.Embedding.ext
    intro i
    exact hσ i
  have hbase : HKOT23.BHH.registerEmbeddingHom w₀ U ∈
      HKOT23.BHH.adjacentQubitGeneratedGroup (b := n+2) (by omega) := by
    rw [← HKOT23.BHH.registerEmbeddingHom_trans]
    exact HKOT23.BHH.adjacent_qubit_gate_mem _ _ _
  have hσmem := HKOT23.BHH.adjacent_wirePermutation_mem n σ
  have hσinv : HKOT23.BHH.basisPermutationHom ((HKOT23.BHH.wirePermutation σ)⁻¹) ∈
      HKOT23.BHH.adjacentQubitGeneratedGroup (b := n+2) (by omega) := by
    rw [map_inv]
    exact Subgroup.inv_mem _ hσmem
  have h := Subgroup.mul_mem _ (Subgroup.mul_mem _ hσmem hbase) hσinv
  rw [HKOT23.BHH.registerEmbedding_conjugate,hw] at h
  exact h
