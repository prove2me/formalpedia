-- Prove2me | Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:49:51.795556+00:00
-- url     : https://prove2.me/theorems/2af6c73c-5d79-5042-bf66-f80822bc8e79
-- title:
--   Fn Eigen Equation Of Forall Geometric Point Statement
-- statement:
--   Definitions and structural lemmas for Fn Eigen Equation Of Forall Geometric Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FnEigenEquationOfForallGeometricPointStatement.lean

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPoint
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_e0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslatePullbackEigensection
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationOfForallGeometricPoint
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FieldBaseChange (constVal isoVal)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


