-- Prove2me | Definitions.hex_4d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyIdempotentImageOpenLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyIdempotentImageOpenLocus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:12:35.626852+00:00
-- url     : https://prove2.me/theorems/4d0a7754-46a8-5df9-b156-d2521b905c17
-- title:
--   Siegel Family Idempotent Image Open Locus
-- statement:
--   Definitions and structural lemmas for Siegel Family Idempotent Image Open Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFamilyIdempotentImageOpenLocus.lean

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenLocusIdempotentImageSiegelStatement
import Definitions.hex_d1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalSiegelAdjointActionPullbackStatement
import Definitions.hex_cb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPullbackWithActionCancellationStatement
import Definitions.hex_96.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageRelationOfPullbackStatement
import Definitions.hex_f0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPullbackOfIdempotentImagesAndActionPullbacStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor GlobalTheory.EndLoc
end GlobalTheory.UPel.HT


