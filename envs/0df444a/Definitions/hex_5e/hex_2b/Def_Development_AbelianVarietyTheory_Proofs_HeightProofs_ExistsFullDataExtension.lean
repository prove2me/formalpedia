-- Prove2me | Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtension
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:08:37.105921+00:00
-- url     : https://prove2.me/theorems/5e2b1b68-8bd5-5172-8611-dadb7cd5b40d
-- title:
--   Exists Full Data Extension
-- statement:
--   Definitions and structural lemmas for Exists Full Data Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullDataExtension.lean

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortGenIndepConnection
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoeffDeltaOKOfCover
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSpecialPrimeLevelCoverOfFieldConditionsStatement
import Definitions.hex_17.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LawsShortOfDeltaOK
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinalJoin2.FullExt
end GlobalTheory.FinalJoin2.FullExt


