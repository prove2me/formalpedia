-- Prove2me | solution 1 for QEC.Distillation.BK05T.tInputError_diagonalInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T04:22:42.289402+00:00
-- url     : https://prove2.me/submissions/704ade4a-04cd-4f6e-9835-6175e1a445e5

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_15.hex_75.Def_QEC_Distillation_FiveQubitT_Input
import Theorems.hex_d0.hex_43.Thm_QEC_Distillation_BK05T_tInputSquaredOverlap_diagonalInput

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
    (epsilon : Real) (hzero : 0 ≤ epsilon) (hone : epsilon ≤ 1) :
    tInputError (tDiagonalInput epsilon hzero hone) = epsilon := by
  rw [tInputError, tInputSquaredOverlap_diagonalInput epsilon hzero hone]
  ring
end QEC.Distillation.BK05T
