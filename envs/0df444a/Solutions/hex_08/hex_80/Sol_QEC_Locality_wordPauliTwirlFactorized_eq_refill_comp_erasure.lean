-- Prove2me | solution 1 for QEC.Locality.wordPauliTwirlFactorized_eq_refill_comp_erasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T13:58:06.418699+00:00
-- url     : https://prove2.me/submissions/037a4265-4e50-4eb0-b6c3-43a898a1b8ce

import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_2d.hex_fd.Def_QEC_Locality_CorrectableRegions_LocalPauliErasureTransfer
import Theorems.hex_10.hex_f3.Thm_QEC_Locality_factorizedBasis_apply
import Theorems.hex_c4.hex_11.Thm_QEC_Locality_operator_ext_factorized_basis
import Theorems.hex_70.hex_2f.Thm_QEC_Locality_wordPauliTwirlFactorized_matrix_element
import Theorems.hex_59.hex_c5.Thm_QEC_Locality_refill_comp_erasure_matrix_element
import Theorems.hex_9d.hex_ea.Thm_QEC_Locality_quantumChannel_ext

set_option autoImplicit false
open QEC QEC.Locality
open scoped TensorProduct BigOperators
open QEC Semantics
open Coding
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Locality
theorem _root_.solution (S : FiniteSubsystem ι) :
    wordPauliTwirlFactorized S =
      QuantumChannel.comp (refillFactorized S) S.erasureChannel := by
  apply quantumChannel_ext
  apply LinearMap.ext
  intro A
  apply operator_ext_factorized_basis S
  intro p q
  rw [factorizedBasis_apply, factorizedBasis_apply]
  rw [wordPauliTwirlFactorized_matrix_element,
    refill_comp_erasure_matrix_element]
end QEC.Locality
