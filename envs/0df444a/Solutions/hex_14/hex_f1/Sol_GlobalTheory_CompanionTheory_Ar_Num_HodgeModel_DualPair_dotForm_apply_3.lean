-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair.dotForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:55.712961+00:00
-- url     : https://prove2.me/submissions/cadf97e1-69a4-4d6e-bc8c-4a8b34563222

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_ac.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrameStatement
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGeneratedStatement
import Definitions.hex_bc.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleLatticeGeneratorsStatement
import Definitions.hex_e9.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleLocalGenerationStatement
import Definitions.hex_43.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsReversedDualBasisStatement
import Definitions.hex_9e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReversedDualTriangularStatement
import Definitions.hex_a7.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagPairChartBundleCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeModel GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair
open GroundTheory.Heights₂.Heights.NumbersDVR (IsVerticalDivisor ratDiv)
theorem solution (Ω : Type) [Field Ω] (r : ℕ) (a b : Fin r → Ω) : dotForm Ω r a b = a ⬝ᵥ b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dotForm; first | rfl | simp_all | ring | omega | grind | aesop)
