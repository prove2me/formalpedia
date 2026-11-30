-- Prove2me | Definitions.hex_32.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsZeroClassEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsZeroClassEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:42.442486+00:00
-- url     : https://prove2.me/theorems/32ffd8ea-6e03-5ee7-a90b-2b677aa8e911
-- title:
--   Has Cech De Rham Periods Zero Class Eq Zero
-- statement:
--   Definitions and structural lemmas for Has Cech De Rham Periods Zero Class Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCechDeRhamPeriodsZeroClassEqZero.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_86.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriodsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


