-- Prove2me | Definitions.hex_3b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricPullbackPolarized
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricPullbackPolarized
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:49:53.986872+00:00
-- url     : https://prove2.me/theorems/3b162de6-b4d9-551a-8eb2-2f92c8d5e58f
-- title:
--   Hodge Metric Pullback Polarized
-- statement:
--   Definitions and structural lemmas for Hodge Metric Pullback Polarized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeMetricPullbackPolarized.lean

import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_4d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualGramHermitianFrameStatement
import Definitions.hex_0b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDerivativeTangentVectorStatement
import Definitions.hex_53.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentRiemannDataStatement
import Definitions.hex_5b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameMultiplicitySumStatement
import Definitions.hex_1c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFramePolarizedPullbackStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFramePolarizationIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option autoImplicit false
namespace GlobalTheory.PullHodge
end GlobalTheory.PullHodge


