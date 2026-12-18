-- Prove2me | Definitions.hex_83.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefDominantWeightPositivity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefDominantWeightPositivity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:02:37.096289+00:00
-- url     : https://prove2.me/theorems/8324bf8d-0993-5f46-8c7b-9c3bc144754d
-- title:
--   Nef Dominant Weight Positivity
-- statement:
--   Definitions and structural lemmas for Nef Dominant Weight Positivity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefDominantWeightPositivity.lean

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Definitions.hex_3b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveTopSelfIntersectionVanishStatement
import Definitions.hex_6b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeDataOutsideSetStatement
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NefDeRhamRoots
end GlobalTheory.NefDeRhamRoots


