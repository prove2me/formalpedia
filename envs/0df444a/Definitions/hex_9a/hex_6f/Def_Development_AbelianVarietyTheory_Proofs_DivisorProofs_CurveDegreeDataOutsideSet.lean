-- Prove2me | Definitions.hex_9a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeDataOutsideSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeDataOutsideSet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:20:32.527482+00:00
-- url     : https://prove2.me/theorems/9a6f076e-647d-51a8-a5db-46b454323fc1
-- title:
--   Curve Degree Data Outside Set
-- statement:
--   Definitions and structural lemmas for Curve Degree Data Outside Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveDegreeDataOutsideSet.lean

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Definitions.hex_3b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataOfCurveData
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_56.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModQCurveHeightLowerBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open Limits


