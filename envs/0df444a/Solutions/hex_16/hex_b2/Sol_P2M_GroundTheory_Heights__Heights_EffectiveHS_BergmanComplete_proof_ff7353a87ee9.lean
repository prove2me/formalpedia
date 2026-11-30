-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanComplete_proof_ff7353a87ee9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:35:42.767036+00:00
-- url     : https://prove2.me/submissions/86b84c00-de8d-4703-8c9d-c7ca8f301172

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_8c.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PBergmanComplete
import Theorems.hex_0c.hex_31.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_aem_dens_6d6a548560af
import Theorems.hex_7b.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_local_bound_d2543aa870a6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_bf.hex_92.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004
import Theorems.hex_72.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_add_dba2f0ba3fbf
import Theorems.hex_4f.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026
import Theorems.hex_26.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49
import Theorems.hex_9e.hex_18.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_mono_a888a0536f83
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace BergmanComplete
theorem _root_.solution (hD : TopDensityChart.Statement) (hW : LocUnifAnalytic.Statement) :
    BergmanComplete.Statement := by
  intro D U _ A L₂ L m ψ hψc hψ G hG hGf hGc
  classical

  have hcau : ∀ c, ∀ y₀ ∈ (A.chart c).target, ∃ R > 0,
      UniformCauchySeqOn (fun n y => G n c ((A.chart c).symm y)) atTop
        (Metric.closedBall y₀ R) := by
    intro c y₀ hy₀
    obtain ⟨R, hR, C, hC, hb⟩ :=
      BergmanCompleteProof.local_bound hD A L₂ L m ψ hψc hψ c y₀ hy₀
    refine ⟨R, hR, Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_⟩
    have ht : Tendsto (fun p : ℕ × ℕ => C * topNormSq A ψ (G p.1 - G p.2)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hGc (Or.inr hC)
    have hε2 : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
    obtain ⟨⟨N₁, N₂⟩, hN⟩ :=
      eventually_atTop.1 (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε2)))
    refine ⟨max N₁ N₂, fun n hn p hp z hz => ?_⟩
    have h1 := (hb _ (sub_mem (hG n) (hG p)) z hz).trans_lt
      (hN (n, p) (Prod.mk_le_mk.2 ⟨le_of_max_le_left hn, le_of_max_le_right hp⟩))
    rw [ENNReal.ofReal_lt_ofReal_iff hε2] at h1
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by simpa using h1)

  let F : Fin A.n → U → ℂ := fun k x =>
    if x ∈ (A.chart k).source then limUnder atTop (fun n => G n k x) else 0
  have hlim : ∀ k x, Tendsto (fun n => G n k x) atTop (𝓝 (F k x)) := by
    intro k x
    by_cases hx : x ∈ (A.chart k).source
    · obtain ⟨R, hR, hU⟩ := hcau k (A.chart k x) ((A.chart k).map_source hx)
      have hcs := hU.cauchySeq (Metric.mem_closedBall_self hR.le)
      simp only [(A.chart k).left_inv hx] at hcs
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
      simp only [F, if_pos hx]
      exact tendsto_nhds_limUnder ⟨a, ha⟩
    · have h0 : ∀ n, G n k x = 0 := fun n => (hG n).2.2 k x hx
      simp only [F, if_neg hx, h0]
      exact tendsto_const_nhds

  have hloc : ∀ k, TendstoLocallyUniformlyOn (fun n y => G n k ((A.chart k).symm y))
      (fun y => F k ((A.chart k).symm y)) atTop (A.chart k).target := by
    intro k u hu y₀ hy₀
    obtain ⟨R, hR, hU⟩ := hcau k y₀ hy₀
    have hT := hU.tendstoUniformlyOn_of_tendsto fun y _ => hlim k ((A.chart k).symm y)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds y₀ hR), hT u hu⟩

  have hF : F ∈ topSections A L₂ L m := by
    refine ⟨fun k j => ?_, fun j k x hx => ?_, fun k x hx => ?_⟩
    · set V := (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart k).source
      have hV : IsOpen V := (A.chart j).continuousOn_symm.isOpen_inter_preimage
        (A.chart j).open_target (A.chart k).open_source
      have hmaps : MapsTo (fun y => A.chart k ((A.chart j).symm y)) V (A.chart k).target :=
        fun y hy => (A.chart k).map_source hy.2
      have hcont : ContinuousOn (fun y => A.chart k ((A.chart j).symm y)) V :=
        (A.chart k).continuousOn.comp ((A.chart j).continuousOn_symm.mono inter_subset_left)
          fun y hy => hy.2
      have h1 := (hloc k).comp _ hmaps hcont
      have h2 : TendstoLocallyUniformlyOn (fun n => G n k ∘ (A.chart j).symm)
          (F k ∘ (A.chart j).symm) atTop V := by
        refine (h1.congr fun n y hy => ?_).congr_right fun y hy => ?_
        · simp [(A.chart k).left_inv hy.2]
        · simp [(A.chart k).left_inv hy.2]
      exact hW D V _ _ hV (fun n => (hG n).1 k j) h2
    · have h1 : Tendsto (fun n => jac A j k x * L₂.g j k x * L.g j k x ^ m * G n k x) atTop
          (𝓝 (jac A j k x * L₂.g j k x * L.g j k x ^ m * F k x)) :=
        (hlim k x).const_mul _
      refine tendsto_nhds_unique (hlim j x) (h1.congr fun n => ?_)
      exact ((hG n).2.1 j k x hx).symm
    · simp [F, if_neg hx]

  have hconv : Tendsto (fun n => topNormSq A ψ (G n - F)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (hGc.eventually (gt_mem_nhds hε))
    rw [eventually_atTop]
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    refine ExtensionProof.chartIntegral_le_of_liminf A
      (fun p k x => ENNReal.ofReal (2 ^ D * ‖(G n - G (p + max N₁ N₂)) k x‖ ^ 2 *
        Real.exp (-ψ k x))) _ ε (fun p k => ?_) (fun p => ?_) (fun k x => ?_)
    · exact BergmanCompleteProof.aem_dens A ψ hψc k ((sub_mem (hG n) (hG _)).1 k)
    · exact (hN (n, p + max N₁ N₂) (Prod.mk_le_mk.2 ⟨le_of_max_le_left hn,
        (le_max_right N₁ N₂).trans (Nat.le_add_left _ _)⟩)).le
    · have ht : Tendsto (fun p => ENNReal.ofReal (2 ^ D * ‖(G n - G (p + max N₁ N₂)) k x‖ ^ 2 *
          Real.exp (-ψ k x))) atTop
          (𝓝 (ENNReal.ofReal (2 ^ D * ‖(G n - F) k x‖ ^ 2 * Real.exp (-ψ k x)))) := by
        have hp := (hlim k x).comp (tendsto_add_atTop_nat (max N₁ N₂))
        refine ENNReal.tendsto_ofReal (((((tendsto_const_nhds (x := G n k x)).sub hp).norm.pow
          2).const_mul _).mul_const _)
      exact ht.liminf_eq.ge
  refine ⟨F, hF, ?_, hconv⟩

  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds zero_lt_one)).exists
  have key : ∀ k x, ENNReal.ofReal (2 ^ D * ‖F k x‖ ^ 2 * Real.exp (-ψ k x)) ≤
      2 * ENNReal.ofReal (2 ^ D * ‖G n k x‖ ^ 2 * Real.exp (-ψ k x)) +
        2 * ENNReal.ofReal (2 ^ D * ‖(G n - F) k x‖ ^ 2 * Real.exp (-ψ k x)) := by
    intro k x
    have h1 : ‖F k x‖ ≤ ‖G n k x‖ + ‖(G n - F) k x‖ := by
      have e : F k x = G n k x - (G n - F) k x := by simp
      rw [e]; exact norm_sub_le _ _
    have h2 : ‖F k x‖ ^ 2 ≤ 2 * ‖G n k x‖ ^ 2 + 2 * ‖(G n - F) k x‖ ^ 2 := by
      nlinarith [norm_nonneg (F k x), norm_nonneg (G n k x), norm_nonneg ((G n - F) k x),
        sq_nonneg (‖G n k x‖ - ‖(G n - F) k x‖)]
    have hc : 0 ≤ 2 ^ D * Real.exp (-ψ k x) := by positivity
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left h2 hc
    nlinarith
  have hsum := ExtensionProof.chartIntegral_mono A key
  rw [ExtensionProof.chartIntegral_add A _ _ fun k =>
      (BergmanCompleteProof.aem_dens A ψ hψc k ((hG n).1 k)).const_mul 2,
    ExtensionProof.chartIntegral_const_mul A 2 (by norm_num),
    ExtensionProof.chartIntegral_const_mul A 2 (by norm_num)] at hsum
  refine hsum.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hGf n),
    ENNReal.mul_lt_top (by norm_num) (hn.trans ENNReal.one_lt_top)⟩)
end BergmanComplete
end GroundTheory.Heights₂.Heights.EffectiveHS
