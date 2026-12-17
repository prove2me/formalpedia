-- Prove2me | Definitions.hex_22.hex_41.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PPolPull
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PPolPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:39:33.840352+00:00
-- url     : https://prove2.me/theorems/2241e804-c96c-55e2-90d2-28d26edfe8da
-- title:
--   PPol Pull
-- statement:
--   Definitions and structural lemmas for PPol Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PPolPull.lean

import Mathlib
import Definitions.hex_9b.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_SigmaSplit
import Definitions.hex_fd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.LocalSmoothExtension
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen


