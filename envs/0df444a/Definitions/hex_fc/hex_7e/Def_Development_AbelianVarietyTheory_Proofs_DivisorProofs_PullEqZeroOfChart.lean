-- Prove2me | Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullEqZeroOfChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullEqZeroOfChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:15:37.929048+00:00
-- url     : https://prove2.me/theorems/fc7ee933-0439-5c6d-a73e-f83faf6115f6
-- title:
--   Pull Eq Zero Of Chart
-- statement:
--   Definitions and structural lemmas for Pull Eq Zero Of Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullEqZeroOfChart.lean

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.KTrivOfLam
open GlobalTheory.CechPic
end GlobalTheory.KTrivOfLam


