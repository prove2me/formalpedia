-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.hasDerivAt_and_isTheta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:46.802673+00:00
-- url     : https://prove2.me/submissions/e909df35-ebfd-4435-a821-935ce80bd17c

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
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_d1.hex_ab.Thm_GlobalTheory_ThetaAllChar_exists_chart
import Theorems.hex_71.hex_bf.Thm_GlobalTheory_ThetaAllChar_hasLevel_dHeis
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_WeilVacMove_contDiff_phase
import Theorems.hex_ab.hex_04.Thm_GlobalTheory_WeilVacMove_continuous_of_level
import Theorems.hex_e3.hex_2d.Thm_GlobalTheory_WeilVacMove_hasDerivAt_exp_mul
import Theorems.hex_99.hex_08.Thm_GlobalTheory_WeilVacMove_heisO_quasi
import Theorems.hex_9f.hex_d8.Thm_GlobalTheory_WeilVacMove_psi_sympl_line
import Theorems.hex_03.hex_5a.Thm_GlobalTheory_WeilVacMove_sm_deriv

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
theorem solution (hψ : IsExpChar ψ) {L : ℝ →+ WO S T} (hL : IsRealDir L) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) :
    (∀ w, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f w) (dHeis ψ S T L f w) 0) ∧
      IsThetaFunO ψ S T (dHeis ψ S T L f) := by
  obtain ⟨θ, σ, h⟩ := exists_chart D
  obtain ⟨hc, -, lam, hl, hlam⟩ := hψ
  have hsm := (smooth_iff_sm_and_real_lines D θ σ h T S).1
  have hline := (smooth_iff_sm_and_real_lines D θ σ h T S).2.1 L hL
  have hfs := (hsm f).1 hf.smooth
  have hd : ∀ w, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f w) (phase lam S T (L 1) w * f w +
      fderiv ℝ (fun x => f (w + iotaW σ T S x)) 0 (piW θ T S (L 1))) 0 := by
    intro w
    have e : (fun t : ℝ => heisO ψ S T (L t) f w) = fun t : ℝ => Complex.exp (t * phase lam S T (L 1) w) *
        f (w + iotaW σ T S (t • piW θ T S (L 1))) := by
      funext t
      rw [heisO, psi_sympl_line hl hlam hL.1 hL.2, ← hline t]
    rw [e]
    exact hasDerivAt_exp_mul _ _ f hfs _ w
  have hs : Sm (iotaW σ T S) (dHeis ψ S T L f) := by
    have e : dHeis ψ S T L f = fun w => phase lam S T (L 1) w * f w +
        fderiv ℝ (fun x => f (w + iotaW σ T S x)) 0 (piW θ T S (L 1)) := funext fun w => (hd w).deriv
    rw [e]
    exact sm_deriv _ _ (contDiff_phase h hl _) f hfs _
  have hlev : ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u (dHeis ψ S T L f) = dHeis ψ S T L f := by
    obtain ⟨U, hU, h1⟩ := hf.level
    exact ⟨U, hU, hasLevel_dHeis hL h1⟩
  refine ⟨fun w => (hd w).differentiableAt.hasDerivAt, fun γ w => ?_, hlev,
    continuous_of_level h hc _ hlev hs, (hsm _).2 hs⟩
  unfold dHeis
  rw [← deriv_const_mul_field]
  congr 1
  funext t
  exact heisO_quasi ψ S T (L t) f hf.quasi γ w
