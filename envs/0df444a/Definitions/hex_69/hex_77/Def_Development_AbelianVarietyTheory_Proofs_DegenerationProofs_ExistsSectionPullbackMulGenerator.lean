-- Prove2me | Definitions.hex_69.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPullbackMulGenerator
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPullbackMulGenerator
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:11:25.793742+00:00
-- url     : https://prove2.me/theorems/69771af7-442f-4bad-983b-9320a41b6898
-- title:
--   Exists Section Pullback Mul Generator
-- statement:
--   Definitions and structural lemmas for Exists Section Pullback Mul Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionPullbackMulGenerator.lean

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
namespace GlobalTheory.ZH.UFib
end GlobalTheory.ZH.UFib
end


