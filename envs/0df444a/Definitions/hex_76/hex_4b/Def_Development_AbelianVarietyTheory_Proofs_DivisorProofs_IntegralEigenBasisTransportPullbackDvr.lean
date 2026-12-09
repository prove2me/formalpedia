-- Prove2me | Definitions.hex_76.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEigenBasisTransportPullbackDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEigenBasisTransportPullbackDvr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T00:21:41.169507+00:00
-- url     : https://prove2.me/theorems/764bc2cc-1fbd-5ba6-bbf9-7624f1ce04c7
-- title:
--   Integral Eigen Basis Transport Pullback Dvr
-- statement:
--   Definitions and structural lemmas for Integral Eigen Basis Transport Pullback Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEigenBasisTransportPullbackDvr.lean

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryExtensionIndependentOfModel
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.BdryUnit
open AlgebraicGeometry CategoryTheory Limits
set_option autoImplicit false
noncomputable section
open MonObj MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.IntEigTransport
end GlobalTheory.IntEigTransport


