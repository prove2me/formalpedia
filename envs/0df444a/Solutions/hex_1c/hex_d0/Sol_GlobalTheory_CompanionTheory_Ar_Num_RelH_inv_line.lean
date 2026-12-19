-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.RelH.inv_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T04:25:10.961195+00:00
-- url     : https://prove2.me/submissions/9d7127bb-0b4c-4c52-a29b-668a8950a54c

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_8a.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleFramesStatement
import Definitions.hex_43.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparisonStatement
import Definitions.hex_99.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericLinearEquivStatement
import Definitions.hex_78.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeCoordinateGeneratorStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_93.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RelH
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.Num.RelH
theorem _root_.solution {u : Ω} (hu : u ≠ 0) (v r m : Ω) :
    u⁻¹ * v = r * (u⁻¹ * m) ↔ v = r * (1 * m) := by
  rw [show r * (u⁻¹ * m) = u⁻¹ * (r * (1 * m)) by ring, mul_right_inj' (inv_ne_zero hu)]
end GlobalTheory.CompanionTheory.Ar.Num.RelH
