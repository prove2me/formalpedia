-- Prove2me | Definitions.hex_17.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LawsShortOfDeltaOK
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_LawsShortOfDeltaOK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:43:51.962789+00:00
-- url     : https://prove2.me/theorems/17154f66-08c1-5099-a73a-b8d9278f302c
-- title:
--   Laws Short Of Delta OK
-- statement:
--   Definitions and structural lemmas for Laws Short Of Delta OK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LawsShortOfDeltaOK.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_40.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SameSpaceOfLawsJ
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinalJoin
end GlobalTheory.FinalJoin


