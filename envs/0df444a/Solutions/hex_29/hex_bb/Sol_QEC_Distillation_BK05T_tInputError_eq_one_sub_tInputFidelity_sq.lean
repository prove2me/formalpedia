-- Prove2me | solution 1 for QEC.Distillation.BK05T.tInputError_eq_one_sub_tInputFidelity_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:32:52.913766+00:00
-- url     : https://prove2.me/submissions/6cbb8f3f-7132-4f9f-bc8e-cee810d63540

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_15.hex_75.Def_QEC_Distillation_FiveQubitT_Input
import Theorems.hex_fc.hex_5d.Thm_QEC_Distillation_BK05T_tInputSquaredOverlap_eq_tInputFidelity_sq

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic
open scoped BigOperators
namespace QEC.Distillation.BK05T
theorem _root_.solution
    (rho : DensityOperator QubitSpace) :
    tInputError rho = 1 - tInputFidelity rho ^ 2 := by
  rw [tInputError, tInputSquaredOverlap_eq_tInputFidelity_sq]
end QEC.Distillation.BK05T
