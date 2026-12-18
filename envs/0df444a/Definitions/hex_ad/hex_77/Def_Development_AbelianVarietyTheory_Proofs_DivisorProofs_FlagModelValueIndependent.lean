-- Prove2me | Definitions.hex_ad.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelValueIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelValueIndependent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T07:47:52.807347+00:00
-- url     : https://prove2.me/theorems/ad7767df-f1b9-59e8-901a-cc913f11ce01
-- title:
--   Flag Model Value Independent
-- statement:
--   Definitions and structural lemmas for Flag Model Value Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagModelValueIndependent.lean

import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_7c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormalModelGenericCorrespondenceStatement
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOverNormalQuasiProjectiveBaseStatement
import Definitions.hex_60.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfDvrLiftThroughFiniteCorrespondenceStatement
import Definitions.hex_fb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFibreCorrespondenceOfIsFiniteFirstStatement
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrExtensionTargetGenericCorrespondenceStatement
import Definitions.hex_91.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCorrespondenceExtendSourceDvrStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsClosureGenericCorrespondenceFstStatement
import Definitions.hex_2a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsClosureGenericCorrespondenceSndStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
namespace GlobalTheory.ExtT
end GlobalTheory.ExtT


