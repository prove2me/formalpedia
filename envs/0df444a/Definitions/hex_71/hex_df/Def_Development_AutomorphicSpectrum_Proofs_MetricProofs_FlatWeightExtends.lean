-- Prove2me | Definitions.hex_71.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlatWeightExtends
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlatWeightExtends
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:51.898484+00:00
-- url     : https://prove2.me/theorems/71df03fb-e0c4-4162-95e1-d389363dd94a
-- title:
--   Flat Weight Extends
-- statement:
--   Definitions and structural lemmas for Flat Weight Extends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlatWeightExtends.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b3.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPshStatement
import Definitions.hex_95.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshExtensionAcrossClosedDenseStatement
import Definitions.hex_ab.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothExtensionAcrossClosedDenseStatement
import Definitions.hex_a1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
import Definitions.hex_5a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundedPshCorrectionLocallySmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder ContDiff
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat
end GlobalTheory.CompanionTheory.Ar.PB.Flat


