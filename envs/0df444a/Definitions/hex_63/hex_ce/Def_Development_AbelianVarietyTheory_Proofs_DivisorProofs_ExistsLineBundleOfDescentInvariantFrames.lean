-- Prove2me | Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleOfDescentInvariantFrames
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleOfDescentInvariantFrames
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:31:11.021615+00:00
-- url     : https://prove2.me/theorems/63cee766-cd1e-59fe-8106-4865681894bc
-- title:
--   Exists Line Bundle Of Descent Invariant Frames
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Of Descent Invariant Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleOfDescentInvariantFrames.lean

import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_d4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOfGeneratorFpqcDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
set_option autoImplicit false
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


