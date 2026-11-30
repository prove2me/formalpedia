-- Prove2me | Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdealStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:22:35.456739+00:00
-- url     : https://prove2.me/theorems/2eb73f94-fb7d-51be-9fc0-54f7d05acdad
-- title:
--   Is Nilpotent Of Nilpotent Divided Powers Ideal Statement
-- statement:
--   Definitions and structural lemmas for Is Nilpotent Of Nilpotent Divided Powers Ideal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNilpotentOfNilpotentDividedPowersIdealStatement.lean

import Mathlib
import Definitions.hex_8d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfNilpotentDividedPowersIdeal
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


