-- Prove2me | Definitions.hex_87.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOfSumBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOfSumBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:28:06.884705+00:00
-- url     : https://prove2.me/theorems/87618e21-2fdc-5270-be20-2049a9312c9f
-- title:
--   Depth Of Sum Bound
-- statement:
--   Definitions and structural lemmas for Depth Of Sum Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthOfSumBound.lean

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Definitions.hex_02.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExpansionIff
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCosetIndicatorExpansionOfDepthPeriodicStatement
import Definitions.hex_80.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthPeriodicOfCosetIndicatorExpansionStatement
import Definitions.hex_6a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatProductDepthPeriodicGcdStatement
import Definitions.hex_1d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDepthConditionsAwayFromTwist
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.DepthUnf GlobalTheory.SumSize GlobalTheory.RowClaim
namespace GlobalTheory.DepthUnf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.DepthUnf
end


