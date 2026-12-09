-- Prove2me | Definitions.hex_27.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieEigenBasisOfIntegralFramedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieEigenBasisOfIntegralFramedPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T19:09:20.115571+00:00
-- url     : https://prove2.me/theorems/27d02e4e-7a11-5089-9fa5-256fb1b7088d
-- title:
--   Exists Lie Eigen Basis Of Integral Framed Point
-- statement:
--   Definitions and structural lemmas for Exists Lie Eigen Basis Of Integral Framed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieEigenBasisOfIntegralFramedPoint.lean

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryExtensionIndependentOfModel
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_12.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEigenBasisTransportPullbackDvrStatement
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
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
noncomputable section
namespace GlobalTheory.IntFrameLift
open ReciprocityTheory.ChartRestriction.G.Semi
end GlobalTheory.IntFrameLift


