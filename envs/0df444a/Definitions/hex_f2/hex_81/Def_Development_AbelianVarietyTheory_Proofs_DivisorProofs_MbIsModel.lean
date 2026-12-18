-- Prove2me | Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbIsModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbIsModel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T06:36:00.402927+00:00
-- url     : https://prove2.me/theorems/f281503e-a803-5833-b15a-954a087e68f6
-- title:
--   Mb Is Model
-- statement:
--   Definitions and structural lemmas for Mb Is Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbIsModel.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNorms
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_54.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConjugateInvariantWeightStatement
import Definitions.hex_cc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightConjugationCompatibilityStatement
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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ApproxModel
end GlobalTheory.ApproxModel


