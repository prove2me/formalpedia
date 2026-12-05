-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.dHeis_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:30:45.51112+00:00
-- url     : https://prove2.me/submissions/594b23ef-f9a8-4548-9e1e-b17f2c936d16

import Mathlib
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Theorems.hex_13.hex_ed.Thm_GlobalTheory_ThetaAllChar_hasDerivAt_and_isTheta
import Theorems.hex_24.hex_4c.Thm_GlobalTheory_ThetaAllChar_heisO_one_mul
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_ThetaAllChar_isExpChar_one
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsExpChar ψ) {L : ℝ →+ WO S T} (hL : IsRealDir L) {Φ g : WO S T → ℂ}
    (hΦ : IsThetaFunO 1 S T Φ) (hg : IsThetaFunO ψ S T g) :
    dHeis ψ S T L (Φ * g) = dHeis 1 S T L Φ * g + Φ * dHeis ψ S T L g := by
  funext w
  have h := ((hasDerivAt_and_isTheta isExpChar_one hL hΦ).1 w).mul ((hasDerivAt_and_isTheta hψ hL hg).1 w)
  simp only [map_zero, heisO_zero] at h
  refine HasDerivAt.deriv (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  exact congrFun (heisO_one_mul (L t) Φ g) w
