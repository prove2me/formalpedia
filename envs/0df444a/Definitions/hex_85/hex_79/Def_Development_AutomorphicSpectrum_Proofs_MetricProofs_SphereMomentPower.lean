-- Prove2me | Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMomentPower
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMomentPower
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:16:30.514452+00:00
-- url     : https://prove2.me/theorems/8579dd9a-2aba-55c6-aecd-a26282d04c9e
-- title:
--   Sphere Moment Power
-- statement:
--   Definitions and structural lemmas for Sphere Moment Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SphereMomentPower.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Definitions.hex_d0.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMeasureStereographicIntegralStatement
import Definitions.hex_35.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_XiPotentialHessianDecompositionStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantCofactorExpansionStatement
import Definitions.hex_89.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.FibN ReciprocityTheory.ChartRestriction.G.AI GroundTheory.Heights₂.Heights.Inter
namespace GlobalTheory.CompanionTheory.Ar.PB.FibN
noncomputable section
def genLin : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℝ) := ∑ i, X i * C (X i)
def coordHom : MvPolynomial (Fin 3) ℝ →+* (S2 → ℝ) :=
  RingHom.pi fun p : S2 => MvPolynomial.eval fun i => (p : E3) i
end
end GlobalTheory.CompanionTheory.Ar.PB.FibN


