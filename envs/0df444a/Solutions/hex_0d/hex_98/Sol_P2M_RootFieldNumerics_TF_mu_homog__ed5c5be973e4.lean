-- Prove2me | solution 1 for P2M_RootFieldNumerics_TF_mu_homog__ed5c5be973e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:24.984766+00:00
-- url     : https://prove2.me/submissions/8197d3bd-1d87-4306-8ab6-ec24ccd95039

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Definitions.hex_91.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TestPolynomialShiftValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.TF
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open Formalism.L2.Geo.WeylPolynomialAlgebra Formalism.L2.Geo.BlockVandermondeForms
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics.TF
theorem _root_.solution (j : ℕ) : (muSmall j : RP Ψ N).IsHomogeneous 1 := by
  unfold muSmall
  split_ifs
  · exact IsHomogeneous.sum _ _ _ (fun _ _ => IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_X ℝ _))
  · refine IsHomogeneous.neg (IsHomogeneous.sum _ _ _ (fun _ _ => IsHomogeneous.sum _ _ _ (fun _ _ => ?_)))
    rw [pow_one]; exact isHomogeneous_X ℝ _
end RootFieldNumerics.TF
