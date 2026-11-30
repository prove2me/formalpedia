-- Prove2me | Definitions.hex_e7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimageSectionsBijectiveAbelianSchemeSnd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimageSectionsBijectiveAbelianSchemeSnd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:25.871958+00:00
-- url     : https://prove2.me/theorems/e74ab9fc-1386-599b-8e08-5130380ff26a
-- title:
--   Is Preimage Sections Bijective Abelian Scheme Snd
-- statement:
--   Definitions and structural lemmas for Is Preimage Sections Bijective Abelian Scheme Snd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPreimageSectionsBijectiveAbelianSchemeSnd.lean

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_42.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyTrivialOfIsoPull
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


