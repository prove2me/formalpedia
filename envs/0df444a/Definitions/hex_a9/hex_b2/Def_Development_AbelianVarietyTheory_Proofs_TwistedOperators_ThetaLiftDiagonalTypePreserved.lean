-- Prove2me | Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalTypePreserved
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalTypePreserved
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T03:41:57.467591+00:00
-- url     : https://prove2.me/theorems/a9b23d09-ec9f-5513-817a-d9cae742290b
-- title:
--   Theta Lift Diagonal Type Preserved
-- statement:
--   Definitions and structural lemmas for Theta Lift Diagonal Type Preserved, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftDiagonalTypePreserved.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalNonvanishingStatement
import Definitions.hex_a6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalFunctionBoundStatement
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.CuspTypeApproxUp
end GlobalTheory.CuspTypeApproxUp


