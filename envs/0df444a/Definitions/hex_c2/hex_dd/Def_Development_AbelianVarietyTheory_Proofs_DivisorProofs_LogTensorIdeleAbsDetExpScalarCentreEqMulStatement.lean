-- Prove2me | Definitions.hex_c2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogTensorIdeleAbsDetExpScalarCentreEqMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogTensorIdeleAbsDetExpScalarCentreEqMulStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T08:25:15.408229+00:00
-- url     : https://prove2.me/theorems/c2dd8f90-be40-5862-b003-b478c2f55a43
-- title:
--   Log Tensor Idele Abs Det Exp Scalar Centre Eq Mul Statement
-- statement:
--   Definitions and structural lemmas for Log Tensor Idele Abs Det Exp Scalar Centre Eq Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogTensorIdeleAbsDetExpScalarCentreEqMulStatement.lean

import Mathlib
import Definitions.hex_d8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogTensorIdeleAbsDetExpScalarCentreEqMul
import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_7d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyLatR
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)


