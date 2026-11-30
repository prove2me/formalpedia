-- Prove2me | Definitions.hex_ee.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorLiftOfAnalyticThickeningStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorLiftOfAnalyticThickeningStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:25.950618+00:00
-- url     : https://prove2.me/theorems/ee532301-431e-5af8-a47d-b585d6632f13
-- title:
--   Exists Tensor Lift Of Analytic Thickening Statement
-- statement:
--   Definitions and structural lemmas for Exists Tensor Lift Of Analytic Thickening Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorLiftOfAnalyticThickeningStatement.lean

import Mathlib
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorLiftOfAnalyticThickening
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


