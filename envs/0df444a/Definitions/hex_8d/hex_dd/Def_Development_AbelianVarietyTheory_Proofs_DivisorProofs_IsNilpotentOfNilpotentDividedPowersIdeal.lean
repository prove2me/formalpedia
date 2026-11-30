-- Prove2me | Definitions.hex_8d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdeal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:13:16.110137+00:00
-- url     : https://prove2.me/theorems/8ddd0eab-05bb-4300-a8b2-328ff077c333
-- title:
--   Is Nilpotent Of Nilpotent Divided Powers Ideal
-- statement:
--   Definitions and structural lemmas for Is Nilpotent Of Nilpotent Divided Powers Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNilpotentOfNilpotentDividedPowersIdeal.lean

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.AnPer
end GlobalTheory.AnPer


