-- Prove2me | Definitions.hex_ee.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExtendEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExtendEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:50.810161+00:00
-- url     : https://prove2.me/theorems/ee307ebb-5e41-55eb-8ab8-948dea36054b
-- title:
--   Exists Extend Embedding
-- statement:
--   Definitions and structural lemmas for Exists Extend Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExtendEmbedding.lean

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_a2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcFunctionalVanishesLowFourierJacobiStatement
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobiStatement
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
namespace GlobalTheory.ArcCM
end GlobalTheory.ArcCM


