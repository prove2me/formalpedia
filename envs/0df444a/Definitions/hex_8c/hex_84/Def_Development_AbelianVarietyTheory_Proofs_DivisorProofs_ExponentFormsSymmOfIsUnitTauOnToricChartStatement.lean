-- Prove2me | Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentFormsSymmOfIsUnitTauOnToricChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentFormsSymmOfIsUnitTauOnToricChartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:23:21.95111+00:00
-- url     : https://prove2.me/theorems/8c845ef1-7c7d-5a3c-92d3-d40292815b81
-- title:
--   Exponent Forms Symm Of Is Unit Tau On Toric Chart Statement
-- statement:
--   Definitions and structural lemmas for Exponent Forms Symm Of Is Unit Tau On Toric Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentFormsSymmOfIsUnitTauOnToricChartStatement.lean

import Mathlib
import Definitions.hex_6e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentFormsSymmOfIsUnitTauOnToricChart
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.RigChart
attribute [local instance] Over.cartesianMonoidalCategory


