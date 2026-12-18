-- Prove2me | Definitions.hex_73.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetrics
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetrics
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:32:31.873686+00:00
-- url     : https://prove2.me/theorems/73e13ce4-42f8-5fed-89a4-636372e6ad5a
-- title:
--   Normal Model For Root Metrics
-- statement:
--   Definitions and structural lemmas for Normal Model For Root Metrics, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelForRootMetrics.lean

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationInvariant
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal
namespace GlobalTheory.GenModel
end GlobalTheory.GenModel


