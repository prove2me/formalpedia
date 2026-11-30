-- Prove2me | Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullOfIsLineBundleIsoOnOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullOfIsLineBundleIsoOnOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:34.851233+00:00
-- url     : https://prove2.me/theorems/6c0bb203-3612-5537-92b7-69668bab060e
-- title:
--   Line Bundle Iso Pull Of Is Line Bundle Iso On Open
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Pull Of Is Line Bundle Iso On Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPullOfIsLineBundleIsoOnOpen.lean

import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


