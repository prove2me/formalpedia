-- Prove2me | Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPreDataLawsOfGeneratorValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPreDataLawsOfGeneratorValues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:27:01.444508+00:00
-- url     : https://prove2.me/theorems/e8776b59-ba6c-56ed-8100-654bd62f92ea
-- title:
--   Degeneration Pre Data Laws Of Generator Values
-- statement:
--   Definitions and structural lemmas for Degeneration Pre Data Laws Of Generator Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationPreDataLawsOfGeneratorValues.lean

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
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
noncomputable section
namespace GlobalTheory.UTau0
namespace GenTr
end GenTr
open GenTr
end GlobalTheory.UTau0


