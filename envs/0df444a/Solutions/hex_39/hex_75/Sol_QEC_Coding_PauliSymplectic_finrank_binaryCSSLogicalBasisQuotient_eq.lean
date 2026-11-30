-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.finrank_binaryCSSLogicalBasisQuotient_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:27:45.131+00:00
-- url     : https://prove2.me/submissions/ef22b30f-971e-4a23-9f62-13d7b1242111

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Theorems.hex_ee.hex_57.Thm_QEC_Coding_LinearCode_dual_dimension_eq_length_sub_dimension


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
omit [DecidableEq ι]
namespace QEC.Coding.PauliSymplectic
theorem _root_.solution
    (xCode zCode : LinearCode (ZMod 2) ι)
    (hdual : zCode.carrier ≤ xCode.dual.carrier) :
    Module.finrank (ZMod 2) (binaryCSSLogicalBasisQuotient xCode zCode) =
      Length (ZMod 2) ι - Dimension xCode - Dimension zCode := by
  have hquot :=
    Submodule.finrank_quotient_add_finrank (binaryCSSXCodeInZDual xCode zCode)
  rw [finrank_binaryCSSXCodeInZDual_eq xCode zCode hdual,
    ← Dimension_eq_finrank_carrier zCode.dual,
    LinearCode.dual_dimension_eq_length_sub_dimension] at hquot
  rw [Nat.sub_right_comm]
  rw [← hquot]
  exact (Nat.add_sub_cancel_right _ _).symm
end QEC.Coding.PauliSymplectic
