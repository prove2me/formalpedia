-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiConnection.ser_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:50:03.763331+00:00
-- url     : https://prove2.me/submissions/d15ff985-eb1f-448d-9e1b-9f3efff572ca

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_5d.hex_04.Thm_Formalism_L2_AlgTh_XiConnection_linSubst_eq
import Theorems.hex_75.hex_f3.Thm_Formalism_L2_AlgTh_XiConnection_linSub_sumC
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_7a.hex_7c.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_linSub_linSub
import Theorems.hex_a6.hex_18.Thm_Formalism_L2_Th1_GD_JL_linSub_linSub
import Theorems.hex_80.hex_e6.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_linSubst
import Theorems.hex_63.hex_40.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_taylorMv_sum
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_62.hex_e6.Thm_Formalism_L2_Th1_H_opUAnalytic
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp
import Theorems.hex_fc.hex_d9.Thm_Formalism_L2_Th1_H_taylorMvLinear
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace Formalism.L2.AlgTh
namespace XiConnection
theorem _root_.solution {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {n : Type} [Fintype n] [DecidableEq n]
    (h : Matrix n n ℂ) (θ : (n → ℂ) → ℂ) (hθ : AnalyticOnNhd ℂ θ Set.univ) {κx κ' : Type} [Fintype κx] [Fintype κ']
    (F : (n → ℂ) → ℂ) (r : κx → ℂ) (t : κx → n → ℂ) (co : κ' → ℂ) (pt : κ' → n → ℂ) (s : ℂ)
    (hfun : (fun z => ∑ k, r k * opU (matH h) (t k) F z) = fun z => ∑ kb, co kb * opU (matH h) (pt kb) θ (s • z))
    {J ν : Type} [Fintype J] [Fintype ν] (v : J → n → ℂ) (A : J → ν → ℂ_[p]) :
    serLin ι h F r t (frameM (ι : ℂ →+* ℂ_[p]) v A) =
      thetaLin (ι : ℂ →+* ℂ_[p]) h θ (fun kb => ι (co kb)) pt
        (frameM (ι : ℂ →+* ℂ_[p]) v (fun j x => ι s * A j x)) := by
  have hFan : ∀ kb, AnalyticAt ℂ (opU (matH h) (pt kb) θ) 0 := fun kb =>
    Formalism.L2.Th1.H.opUAnalytic (n → ℂ) (matH h) (pt kb) θ hθ 0 (Set.mem_univ _)
  obtain ⟨hGan, hGtay⟩ := Formalism.L2.Th1.H.FormalGroupLawNegation.taylorMv_sum Formalism.L2.Th1.H.taylorMvLinear
    (Finset.univ : Finset κ') co (fun kb => opU (matH h) (pt kb) θ) hFan
  have hcomp : taylorMv (fun w => ∑ kb ∈ (Finset.univ : Finset κ'),
      co kb * opU (matH h) (pt kb) θ ((Matrix.diagonal fun _ => s).mulVec w)) =
      linSubst (Matrix.diagonal fun _ => s)
        (taylorMv fun z => ∑ kb ∈ (Finset.univ : Finset κ'), co kb * opU (matH h) (pt kb) θ z) :=
    Formalism.L2.Th1.H.taylorMvComp n n (Matrix.diagonal fun _ => s)
      (fun z => ∑ kb ∈ (Finset.univ : Finset κ'), co kb * opU (matH h) (pt kb) θ z) hGan
  have hmv : ∀ w : n → ℂ, (Matrix.diagonal fun _ => s).mulVec w = s • w := fun w => by
    funext i; rw [Matrix.mulVec_diagonal]; rfl
  have hfun2 : (fun z => ∑ kb ∈ (Finset.univ : Finset κ'), co kb * opU (matH h) (pt kb) θ (s • z)) =
      fun w => ∑ kb ∈ (Finset.univ : Finset κ'),
        co kb * opU (matH h) (pt kb) θ ((Matrix.diagonal fun _ => s).mulVec w) := by
    funext w; rw [hmv]
  have hmat : (fun i x => ∑ w, (fun i j => ((Matrix.diagonal fun _ => s).map (ι : ℂ →+* ℂ_[p])) i j) i w *
      frameM (ι : ℂ →+* ℂ_[p]) v A w x) = frameM (ι : ℂ →+* ℂ_[p]) v (fun j x => ι s * A j x) := by
    funext i x
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp only [if_true, RingEquiv.coe_toRingHom]
      unfold frameM
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro w _ hw
      rw [if_neg (Ne.symm hw), map_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  unfold serLin
  rw [hfun, hfun2, hcomp, Formalism.L2.Th1.H.FormalGroupLawNegation.map_linSubst, linSubst_eq, Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_linSub,
    hmat, hGtay, map_sum]
  simp only [map_mul, MvPowerSeries.map_C]
  rw [linSub_sumC]
  rfl
end XiConnection
end Formalism.L2.AlgTh
