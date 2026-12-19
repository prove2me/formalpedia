-- Prove2me | Definitions.hex_77.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvPSizeRowsDlog
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvPSizeRowsDlog
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T23:54:19.907141+00:00
-- url     : https://prove2.me/theorems/77866212-86d6-5743-b85f-fc7ff6a95c46
-- title:
--   Ev PSize Rows Dlog
-- statement:
--   Definitions and structural lemmas for Ev PSize Rows Dlog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvPSizeRowsDlog.lean

import Mathlib
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_bb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTestSetting
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeastSplitAuxiliaryPrimeLtScaleBound
import Definitions.hex_a0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightOnePlacesAreTwistPlacesOfWitness
import Definitions.hex_7d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BwitFrameTwists
import Definitions.hex_3e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowEListPinPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.RowEx GlobalTheory.Mem.LiteralAutomorphy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.LiteralAutomorphy.GridRow
end GlobalTheory.Mem.LiteralAutomorphy.GridRow
end


