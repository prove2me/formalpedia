-- Prove2me | Definitions.hex_7c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaFourth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaFourth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T22:28:45.60202+00:00
-- url     : https://prove2.me/theorems/7c0095a5-dff8-56ff-a5da-d88eff60135d
-- title:
--   Negative Parabolic Theta Fourth
-- statement:
--   Definitions and structural lemmas for Negative Parabolic Theta Fourth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeParabolicThetaFourth.lean

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_89.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaSecondStatement
import Definitions.hex_e2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodParOfSigOK
import Definitions.hex_f3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalCuspidalStatement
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
namespace GlobalTheory.UpTypeLift
end GlobalTheory.UpTypeLift


