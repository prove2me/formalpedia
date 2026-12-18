-- Prove2me | Definitions.hex_97.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModuleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModuleStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:31:42.853365+00:00
-- url     : https://prove2.me/theorems/97548469-2e55-58c3-a8a9-19b0a3ac85c9
-- title:
--   De Rham Cohomology Projective Module Statement
-- statement:
--   Definitions and structural lemmas for De Rham Cohomology Projective Module Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamCohomologyProjectiveModuleStatement.lean

import Mathlib
import Definitions.hex_9a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModule
import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory


