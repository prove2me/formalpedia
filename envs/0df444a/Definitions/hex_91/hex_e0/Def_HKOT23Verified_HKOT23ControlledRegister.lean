-- Prove2me | Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
-- name    : HKOT23Verified_HKOT23ControlledRegister
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:12.633562+00:00
-- url     : https://prove2.me/theorems/91e0dd82-dc4a-5b1e-b6df-a7c10e10bfbe
-- statement:
--   For $n$ control bits and a one-qubit unitary $U$, define the unitary on $n+1$ wires that applies $U$ on wire zero precisely when every remaining control bit is true. Otherwise it acts as the identity. The definitions include the head-tail basis bijection and the Boolean predicate for all controls being true.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23ControlledRegister.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

theorem blockDiagonalMatrix_mul {C I : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] (A B : C → Matrix I I ℂ) :
    blockDiagonalMatrix A*blockDiagonalMatrix B=blockDiagonalMatrix (fun c => A c*B c) := by
  classical
  ext x y
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonalMatrix,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  split_ifs with h
  · rw [h]
  · rfl

theorem blockDiagonalMatrix_conjTranspose {C I : Type*} [DecidableEq C]
    (A : C → Matrix I I ℂ) :
    (blockDiagonalMatrix A).conjTranspose=blockDiagonalMatrix (fun c => (A c).conjTranspose) := by
  classical
  ext x y
  by_cases h : x.1=y.1
  · simp [blockDiagonalMatrix,Matrix.conjTranspose_apply,h]
  · simp [blockDiagonalMatrix,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem blockDiagonalMatrix_one {C I : Type*} [DecidableEq C] [DecidableEq I] :
    blockDiagonalMatrix (fun _ : C => (1:Matrix I I ℂ))=1 := by
  ext x y
  by_cases h : x.1=y.1 <;> by_cases h' : x.2=y.2 <;>
    simp [blockDiagonalMatrix,Matrix.one_apply,Prod.ext_iff,h,h']

theorem blockDiagonalMatrix_unitary {C I : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I] (A : C → Matrix.unitaryGroup I ℂ) :
    blockDiagonalMatrix (fun c => (A c).val) ∈ Matrix.unitaryGroup (C × I) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
    blockDiagonalMatrix_conjTranspose,blockDiagonalMatrix_mul]
  have he : (fun c => (A c).val*(A c).val.conjTranspose)=(fun _ : C => (1:Matrix I I ℂ)) := by
    funext c
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (A c).property
  rw [he,blockDiagonalMatrix_one]

def tailHeadEquiv (n : ℕ) : Qubits (n+1) ≃ Qubits n × Bool where
  toFun x := (Fin.tail x,x 0)
  invFun x := Fin.cons x.2 x.1
  left_inv x := Fin.cons_self_tail x
  right_inv x := by cases x; simp

noncomputable def controlsTrue {n : ℕ} (x : Qubits n) : Bool := by
  classical
  exact decide (∀ i,x i=true)



/-- The source multi-controlled U on n controls, with the target on wire
zero and the controls on the remaining wires. -/
noncomputable def multiControlUnitary (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (Qubits (n+1)) ℂ :=
  ⟨(blockDiagonalMatrix (fun r : Qubits n =>
      (if controlsTrue r then U else 1).val)).submatrix (tailHeadEquiv n) (tailHeadEquiv n),
    Unitary.map_mem (section5_reindex_hom (tailHeadEquiv n).symm).toStarAlgHom
      (blockDiagonalMatrix_unitary (fun r : Qubits n => if controlsTrue r then U else 1))⟩



end HKOT23.BHH

end


