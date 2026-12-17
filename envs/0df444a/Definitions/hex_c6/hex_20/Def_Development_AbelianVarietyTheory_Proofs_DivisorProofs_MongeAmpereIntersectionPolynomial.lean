-- Prove2me | Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:12.238744+00:00
-- url     : https://prove2.me/theorems/c620c3f8-4e8d-58f2-892a-e10003480c73
-- title:
--   Monge Ampere Intersection Polynomial
-- statement:
--   Definitions and structural lemmas for Monge Ampere Intersection Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereIntersectionPolynomial.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_f1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombinationStatement
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependentStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialCombinationChartStatement
import Definitions.hex_93.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGramStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
  GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo
open CategoryTheory AlgebraicGeometry
namespace GlobalTheory.ChernWeilLine
end GlobalTheory.ChernWeilLine


