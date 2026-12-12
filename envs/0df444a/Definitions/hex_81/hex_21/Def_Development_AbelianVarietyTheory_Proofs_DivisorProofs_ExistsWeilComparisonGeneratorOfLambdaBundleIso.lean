-- Prove2me | Definitions.hex_81.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilComparisonGeneratorOfLambdaBundleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilComparisonGeneratorOfLambdaBundleIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:58:17.903478+00:00
-- url     : https://prove2.me/theorems/81215db3-a011-54d2-a79d-cd3c1c8a90f6
-- title:
--   Exists Weil Comparison Generator Of Lambda Bundle Iso
-- statement:
--   Definitions and structural lemmas for Exists Weil Comparison Generator Of Lambda Bundle Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilComparisonGeneratorOfLambdaBundleIso.lean

import Mathlib
import Definitions.hex_be.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.WeilCmp
namespace GlobalTheory.Mum.Two.WeilCmp
end GlobalTheory.Mum.Two.WeilCmp


