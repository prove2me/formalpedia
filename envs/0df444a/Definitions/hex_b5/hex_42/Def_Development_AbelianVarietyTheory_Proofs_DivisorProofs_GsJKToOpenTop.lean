-- Prove2me | Definitions.hex_b5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsJKToOpenTop
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsJKToOpenTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:34:32.751527+00:00
-- url     : https://prove2.me/theorems/b542898e-4705-50aa-aa2f-996c39785fa9
-- title:
--   Gs JKTo Open Top
-- statement:
--   Definitions and structural lemmas for Gs JKTo Open Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GsJKToOpenTop.lean

import Mathlib
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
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
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
open GlobalTheory.Mum.UnitValuedLeadingSection
noncomputable section
namespace GlobalTheory.Mum.UnitValuedLeadingSection
open Formalism.L2.Pj GlobalTheory.PsiCoordLocal
end GlobalTheory.Mum.UnitValuedLeadingSection


