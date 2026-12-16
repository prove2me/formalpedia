-- Prove2me | Definitions.hex_c4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedVacuaDifferByTwistValuesLargeDepth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedVacuaDifferByTwistValuesLargeDepth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:28:03.992261+00:00
-- url     : https://prove2.me/theorems/c46a6865-f0c0-5959-8027-097f1da4a646
-- title:
--   Unfolded Vacua Differ By Twist Values Large Depth
-- statement:
--   Definitions and structural lemmas for Unfolded Vacua Differ By Twist Values Large Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldedVacuaDifferByTwistValuesLargeDepth.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_dc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RootOfUnityThetaTwist
import Definitions.hex_72.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVacuumBasePointFamilyEveryTupleStatement
import Definitions.hex_cb.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumBasePointUniqueAllTuplesStatement
import Definitions.hex_37.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistCharacterMemTwistFiniteValueProductSubgroupStatement
import Definitions.hex_20.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingJointDataTwistRatioAtDetRootsStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowVacTw
end GlobalTheory.RowVacTw
end


