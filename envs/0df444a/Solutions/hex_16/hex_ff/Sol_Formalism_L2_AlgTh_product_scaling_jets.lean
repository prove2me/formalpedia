-- Prove2me | solution 1 for Formalism.L2.AlgTh.product_scaling_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:22.051117+00:00
-- url     : https://prove2.me/submissions/14a9e866-4bb3-407e-b451-802e4e4ffafb

import Definitions.hex_96.hex_a6.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementA
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_3d.hex_39.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_JetsInOfOneVariable
import Theorems.hex_7d.hex_e1.Thm_Formalism_L2_AlgTh_LinearSubstitutionJets_linSub_scl
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_30.hex_c2.Thm_Formalism_L2_Th1_G_HurwitzJetIntegrality_jetsIn_prod
import Theorems.hex_ea.hex_c1.Thm_Formalism_L2_Th1_G_jetsInNorm
import Theorems.hex_e7.hex_c3.Thm_Formalism_L2_Th1_G_jetsIn_prod
import Theorems.hex_d3.hex_bd.Thm_Formalism_L2_Th1_G_jetsRing
import Theorems.hex_e2.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_prod
import Theorems.hex_fa.hex_72.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_prod
import Theorems.hex_0c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_prod
import Theorems.hex_42.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_prod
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.G (linSub JetsIn JetsIn1)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)
open Formalism.InvariantFactorPaths.G7 (at1)
open LinearSubstitutionJets
namespace Formalism.L2.AlgTh
theorem _root_.solution : ProdScaleJets := by
  intro K _ _ κ n _ _ _ c r H hr hH
  classical
  have hB : ∀ a : K, a ∈ Formalism.G.unitBall K ↔ ‖a‖ ≤ 1 := fun a => Iff.rfl
  refine (Formalism.L2.Th1.G.jetsInNorm K n _).mpr ?_
  rw [linSub_scl]
  obtain ⟨hC, -, hadd, -, hmul⟩ := Formalism.L2.Th1.G.jetsRing K (Formalism.G.unitBall K) n

  have hfac : ∀ k i, JetsIn (Formalism.G.unitBall K)
      (MvPowerSeries.rescale (fun _ => c) (at1 i (H k i) : MvPowerSeries n K)) := by
    intro k i κ'
    rw [MvPowerSeries.coeff_rescale]
    unfold at1
    rw [PowerSeries.coeff_subst_single, hB]
    split_ifs with h
    · have hm : mfact κ' = (κ' i).factorial := by
        conv_lhs => rw [h]
        rw [mfact, Finsupp.prod_single_index (by simp)]
      have hp : (κ'.prod fun _ m => c ^ m) = c ^ (κ' i) := by
        conv_lhs => rw [h]
        rw [Finsupp.prod_single_index (by simp)]
      rw [hm, hp]
      calc ‖((κ' i).factorial : K) * (c ^ κ' i * PowerSeries.coeff (κ' i) (H k i))‖
          = ‖((κ' i).factorial : K) * PowerSeries.coeff (κ' i) (H k i)‖ * ‖c‖ ^ κ' i := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow]
            ring
        _ ≤ 1 := hH k i (κ' i)
    · simp
  have hCr : ∀ k, JetsIn (Formalism.G.unitBall K)
      (MvPowerSeries.rescale (fun _ => c) (MvPowerSeries.C (r k) : MvPowerSeries n K)) := by
    intro k
    have hres : MvPowerSeries.rescale (fun _ => c) (MvPowerSeries.C (r k) : MvPowerSeries n K) =
        MvPowerSeries.C (r k) := by
      ext κ'
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
      split_ifs with h
      · subst h
        simp
      · rw [mul_zero]
    rw [hres]
    exact hC _ ((hB _).mpr (hr k))
  unfold Formalism.L2.Th1.E.thetaProd
  rw [map_sum]
  refine Finset.sum_induction _ (JetsIn (Formalism.G.unitBall K)) (fun f g hf hg => hadd f g hf hg) ?_ ?_
  · simpa using hC 0 (Formalism.G.unitBall K).zero_mem
  · intro k _
    rw [map_mul, map_prod]
    exact hmul _ _ (hCr k)
      (Formalism.L2.Th1.G.HurwitzJetIntegrality.jetsIn_prod Formalism.L2.Th1.G.jetsRing _ _ _ fun i _ => hfac k i)
end Formalism.L2.AlgTh
