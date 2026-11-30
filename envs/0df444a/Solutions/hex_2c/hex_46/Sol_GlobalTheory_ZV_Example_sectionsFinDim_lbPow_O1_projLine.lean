-- Prove2me | solution 1 for GlobalTheory.ZV.Example.sectionsFinDim_lbPow_O1_projLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:12.184083+00:00
-- url     : https://prove2.me/submissions/621aa35d-697b-4939-bb8f-273c3c2168ff

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ed.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_H0IsIffNonemptyLinearEquiv
import Theorems.hex_f9.hex_f2.Thm_GlobalTheory_ZV_Example_sectionsFinDim_lbPow_O1_projSpace
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_ProjCut_finrank_homogeneousSubmodule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZV
variable {K : Type} [Field K] {X Y : Scheme.{0}}
open GlobalTheory.ZV.Example
open GlobalTheory.ProjSpace MvPolynomial
namespace GlobalTheory.ZV.Example
theorem _root_.solution (e : ℕ) : SectionsHaveFiniteDimension (PSpace.str K 1) (lbPow (O1 K 1) e) (e + 1) := by
  have h := sectionsFinDim_lbPow_O1_projSpace (K := K) 0 e
  rwa [ProjCut.finrank_homogeneousSubmodule, Fintype.card_fin, show e + (0 + 2) - 1 = e + 1 by omega,
    Nat.choose_succ_self_right] at h
end GlobalTheory.ZV.Example
