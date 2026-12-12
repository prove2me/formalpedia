-- Prove2me | Definitions.hex_24.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseGlobalUnitAbelianSchemeBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseGlobalUnitAbelianSchemeBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:21.640092+00:00
-- url     : https://prove2.me/theorems/2418b0ba-d497-5ee9-9cdc-8615f6c9dc5b
-- title:
--   Exists Base Global Unit Abelian Scheme Base Change
-- statement:
--   Definitions and structural lemmas for Exists Base Global Unit Abelian Scheme Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseGlobalUnitAbelianSchemeBaseChange.lean

import Mathlib
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulIncl
import Definitions.hex_b8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterEqOneOfDescendedLineBundleTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TwoTors
set_option autoImplicit false
namespace GlobalTheory.CharKer
end GlobalTheory.CharKer


