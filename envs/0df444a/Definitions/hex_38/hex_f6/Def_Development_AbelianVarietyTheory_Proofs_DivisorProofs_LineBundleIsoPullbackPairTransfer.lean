-- Prove2me | Definitions.hex_38.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackPairTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackPairTransfer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:24.356571+00:00
-- url     : https://prove2.me/theorems/38f6f24b-09bc-494b-8c35-681e00850491
-- title:
--   Line Bundle Iso Pullback Pair Transfer
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Pullback Pair Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPullbackPairTransfer.lean

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullIsoCongr
end GlobalTheory.PullIsoCongr


