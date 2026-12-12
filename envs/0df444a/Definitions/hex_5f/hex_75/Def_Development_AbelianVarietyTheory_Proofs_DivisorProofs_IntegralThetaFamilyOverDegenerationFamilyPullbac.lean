-- Prove2me | Definitions.hex_5f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralThetaFamilyOverDegenerationFamilyPullbac
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralThetaFamilyOverDegenerationFamilyPullbac
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:15:33.578598+00:00
-- url     : https://prove2.me/theorems/5f750a75-874f-548c-be8a-a9445138669b
-- title:
--   Integral Theta Family Over Degeneration Family Pullbac
-- statement:
--   Definitions and structural lemmas for Integral Theta Family Over Degeneration Family Pullbac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralThetaFamilyOverDegenerationFamilyPullbac.lean

import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfExpT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.UpExt GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
namespace GlobalTheory.Mum.UpExt
end GlobalTheory.Mum.UpExt


