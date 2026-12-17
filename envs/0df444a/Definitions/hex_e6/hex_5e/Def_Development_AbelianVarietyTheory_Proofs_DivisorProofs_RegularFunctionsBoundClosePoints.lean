-- Prove2me | Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsBoundClosePoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsBoundClosePoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:07:39.829891+00:00
-- url     : https://prove2.me/theorems/e65ec81c-e0c3-5b79-b9b1-b8df78c0789b
-- title:
--   Regular Functions Bound Close Points
-- statement:
--   Definitions and structural lemmas for Regular Functions Bound Close Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFunctionsBoundClosePoints.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_67.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerOfInducedBundleGenerated
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBoundStatement
import Definitions.hex_76.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsMetricLowerBoundStatement
import Definitions.hex_30.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HtLocBound
end GlobalTheory.HtLocBound


