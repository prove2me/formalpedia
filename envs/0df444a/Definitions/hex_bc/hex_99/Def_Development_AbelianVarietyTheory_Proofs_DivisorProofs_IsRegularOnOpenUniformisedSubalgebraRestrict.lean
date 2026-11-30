-- Prove2me | Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedSubalgebraRestrict
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedSubalgebraRestrict
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:01:28.793731+00:00
-- url     : https://prove2.me/theorems/bc99edbe-1a6c-53d2-a74a-94e37bc769c5
-- title:
--   Is Regular On Open Uniformised Subalgebra Restrict
-- statement:
--   Definitions and structural lemmas for Is Regular On Open Uniformised Subalgebra Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularOnOpenUniformisedSubalgebraRestrict.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RegAlg
end GlobalTheory.RegAlg


