-- Prove2me | solution 1 for HKOT23.BHH.patternControlUnitary_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:09.205811+00:00
-- url     : https://prove2.me/submissions/30394399-8ed9-4bd7-a8a3-7c612ad0b2d1

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_4b.hex_b2.Thm_HKOT23_BHH_generated_small_gate_circuit
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH









theorem small_gate_mem_generated {k b : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (U : Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin b) :
    registerEmbeddingHom w U ∈ smallGateGeneratedGroup b := by
  exact Subgroup.subset_closure ⟨k,hk,hk2,U,w,rfl⟩





end HKOT23.BHH

end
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







theorem flipSetEquiv_empty (b : ℕ) : flipSetEquiv (∅ : Finset (Fin b))=1 := by
  ext x i
  simp [flipSetEquiv]

theorem flipSetEquiv_insert {b : ℕ} (s : Finset (Fin b)) (i : Fin b) (hi : i ∉ s) :
    flipSetEquiv (insert i s)=flipSetEquiv {i}*flipSetEquiv s := by
  ext x j
  by_cases h : j=i
  · subst j; simp [flipSetEquiv,hi]
  · simp [flipSetEquiv,h]

theorem flipSetEquiv_singleton_mem_smallGate {b : ℕ} (i : Fin b) :
    basisPermutationHom (flipSetEquiv {i}) ∈ smallGateGeneratedGroup b := by
  classical
  let g := pauliXApp i
  have hg := small_gate_mem_generated (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (⟨g.gate.mat,g.mem.1⟩ : Matrix.unitaryGroup (Qubits 1) ℂ) g.wires
  have he : basisPermutationHom (flipSetEquiv {i})=
      registerEmbeddingHom g.wires ⟨g.gate.mat,g.mem.1⟩ := by
    apply Subtype.ext
    ext x y
    rw [basisPermutationHom_entry]
    change (if x=flipSetEquiv {i} y then (1:ℂ) else 0)=
      embedOp (pauliXApp i).gate.mat (pauliXApp i).wires x y
    rw [pauliXApp,embedOp_gate1App_entry]
    have heq : x=flipSetEquiv {i} y ↔
        (∀ j,j ≠ i → x j=y j) ∧ x i= !y i := by
      constructor
      · intro h; subst x; simp [flipSetEquiv]
      · rintro ⟨hoff,hi⟩
        funext j
        by_cases h : j=i
        · subst j; simpa [flipSetEquiv] using hi
        · simpa [flipSetEquiv,h] using hoff j h
    simp only [heq]
    by_cases hoff : ∀ j,j ≠ i → x j=y j
    · rw [if_pos hoff]
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy,pauliX] <;> exact hoff
    · simp [hoff]
  exact he.symm ▸ hg

/-- Arbitrary positive/negative control patterns can be selected using
only one-qubit X gates; no extra qubit is used. -/
theorem flipSetEquiv_mem_smallGate {b : ℕ} (s : Finset (Fin b)) :
    basisPermutationHom (flipSetEquiv s) ∈ smallGateGeneratedGroup b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [flipSetEquiv_empty,map_one]; exact Subgroup.one_mem _
  | @insert i s hi ih =>
    rw [flipSetEquiv_insert s i hi,map_mul]
    exact Subgroup.mul_mem _ (flipSetEquiv_singleton_mem_smallGate i) ih

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

















theorem patternControlUnitary_mem_smallGate {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    patternControlUnitary pat U ∈ smallGateGeneratedGroup (n+1) := by
  have h := flipSetEquiv_mem_smallGate (patternFlipSet pat)
  have h' : basisPermutationHom ((flipSetEquiv (patternFlipSet pat))⁻¹) ∈
      smallGateGeneratedGroup (n+1) := by
    rw [map_inv]
    exact Subgroup.inv_mem _ h
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (flipSetEquiv_mem_smallGate _) (multiControlUnitary_mem_smallGate n U))
    h'





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ c : Circuit QuantumLTF.Membership.gates12 (n+1),c.unitary=(HKOT23.BHH.patternControlUnitary pat U).val :=
  HKOT23.BHH.generated_small_gate_circuit _ (HKOT23.BHH.patternControlUnitary_mem_smallGate pat U)
