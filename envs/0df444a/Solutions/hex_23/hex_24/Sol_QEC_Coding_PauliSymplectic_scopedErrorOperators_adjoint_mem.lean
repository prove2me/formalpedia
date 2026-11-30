-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.scopedErrorOperators_adjoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:07:59.724561+00:00
-- url     : https://prove2.me/submissions/4a921f84-6f85-4750-9387-a71da478b807

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Theorems.hex_07.hex_fe.Thm_QEC_Coding_PauliSymplectic_mem_scopedByWeight_binaryDagger
import Theorems.hex_6e.hex_5f.Thm_QEC_Coding_PauliSymplectic_mem_scopedErrorOperators_iff
import Theorems.hex_f1.hex_61.Thm_QEC_Coding_PauliSymplectic_toQubitOperator_binaryDagger

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
namespace QEC.Coding.PauliSymplectic
theorem _root_.solution {B : Nat}
    {E : Semantics.Operator (Semantics.Qubit.QubitRegister ι)}
    (hE : E ∈ scopedErrorOperators (ι := ι) B) :
    LinearMap.adjoint E ∈ scopedErrorOperators (ι := ι) B := by
  rw [mem_scopedErrorOperators_iff] at hE ⊢
  rcases hE with ⟨P, hP, rfl⟩
  exact ⟨binaryDagger P, mem_scopedByWeight_binaryDagger hP, toQubitOperator_binaryDagger P⟩
end QEC.Coding.PauliSymplectic
