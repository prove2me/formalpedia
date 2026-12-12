-- Prove2me | Definitions.hex_4e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValuePullbackBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValuePullbackBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:16.347507+00:00
-- url     : https://prove2.me/theorems/4eaab4a0-c39a-50c5-8673-e0f38a188ab4
-- title:
--   Is Twisted Theta Value Pullback Base Change
-- statement:
--   Definitions and structural lemmas for Is Twisted Theta Value Pullback Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTwistedThetaValuePullbackBaseChange.lean

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPoinc.USum
end GlobalTheory.UPoinc.USum


