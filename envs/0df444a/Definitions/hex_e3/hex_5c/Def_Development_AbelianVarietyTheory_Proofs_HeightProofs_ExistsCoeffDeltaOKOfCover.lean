-- Prove2me | Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoeffDeltaOKOfCover
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoeffDeltaOKOfCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:09:17.814345+00:00
-- url     : https://prove2.me/theorems/e35c6a43-d0a2-501f-82cd-b673d9076045
-- title:
--   Exists Coeff Delta OKOf Cover
-- statement:
--   Definitions and structural lemmas for Exists Coeff Delta OKOf Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCoeffDeltaOKOfCover.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEquivariantFunOnSpanningFamilies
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
namespace GlobalTheory
end GlobalTheory


