-- Prove2me | Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaThird
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaThird
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:52:36.466761+00:00
-- url     : https://prove2.me/theorems/4b4d5cdb-0d42-5161-ad6e-0d51b8c15a08
-- title:
--   Negative Parabolic Theta Third
-- statement:
--   Definitions and structural lemmas for Negative Parabolic Theta Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeParabolicThetaThird.lean

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_3e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalTypePreservedStatement
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaSecond
import Definitions.hex_20.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftLowerTowerVanishing
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfApproxAlt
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
namespace GlobalTheory.UpCuspLift
end GlobalTheory.UpCuspLift


