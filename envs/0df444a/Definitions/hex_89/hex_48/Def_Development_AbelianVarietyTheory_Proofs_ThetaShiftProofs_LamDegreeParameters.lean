-- Prove2me | Definitions.hex_89.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LamDegreeParameters
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LamDegreeParameters
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:52:12.227485+00:00
-- url     : https://prove2.me/theorems/8948e09a-0ded-5e84-9974-2630568ebcb2
-- title:
--   Lam Degree Parameters
-- statement:
--   Definitions and structural lemmas for Lam Degree Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LamDegreeParameters.lean

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_16.hex_69.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieStatementsIffLibrary
import Definitions.hex_cd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamIndLenDeg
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


