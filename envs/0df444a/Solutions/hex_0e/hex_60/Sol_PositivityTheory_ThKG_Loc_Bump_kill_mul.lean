-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.kill_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:30.89324+00:00
-- url     : https://prove2.me/submissions/77a914d5-1f46-4f20-9727-7ea2678a4433

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Theorems.hex_da.hex_5b.Thm_PositivityTheory_ThKG_Loc_Bump_ex_temp
import Theorems.hex_fd.hex_94.Thm_PositivityTheory_ThKG_Loc_Bump_ex_deriv
import Theorems.hex_03.hex_48.Thm_PositivityTheory_ThKG_Loc_Bump_semi_mul
import Theorems.hex_a7.hex_22.Thm_PositivityTheory_ThKG_Loc_Bump_cont_mod
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cf.hex_53.Thm_PositivityTheory_ThKG_Loc_Bump_exists_density
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ContDiff
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (hS : WeakInt) (l : 𝓢(X, ℂ) →L[ℂ] ℂ) (g : 𝓢(X, ℂ))
    (h : ∀ L, l (SchwartzMap.smulLeftCLM ℂ (ex L) g) = 0) (φ : 𝓢(X, ℂ)) : l (SchwartzMap.smulLeftCLM ℂ φ g) = 0 := by
  borelize X
  obtain ⟨a, ha⟩ := exists_density φ
  let Λ : X →L[ℝ] X →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ
  have hc : Continuous fun η => a η • SchwartzMap.smulLeftCLM ℂ (ex (Λ η)) g :=
    a.continuous.smul ((cont_mod g).comp Λ.continuous)
  obtain ⟨f, hf⟩ := hS X X volume _ hc fun k j => by
    obtain ⟨C, hC, hb⟩ := semi_mul g k j
    have ht : (fun η : X => (1 + ‖Λ‖ ^ 2 * ‖η‖ ^ 2) ^ j).HasTemperateGrowth := by fun_prop
    refine Integrable.mono' (((SchwartzMap.smulLeftCLM ℂ (fun η : X => (1 + ‖Λ‖ ^ 2 * ‖η‖ ^ 2) ^ j) a).integrable.norm).mul_const
      (2 ^ j * C)) (((schwartz_withSeminorms ℂ X ℂ).continuous_seminorm (k, j)).comp hc).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _), map_smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h1 : ‖Λ η‖ ≤ 2 * (1 + ‖Λ‖ ^ 2 * ‖η‖ ^ 2) := by
      nlinarith [Λ.le_opNorm η, sq_nonneg (‖Λ‖ * ‖η‖ - 1), sq_nonneg (‖Λ‖ * ‖η‖)]
    have h0 : (1 : ℝ) ≤ 2 * (1 + ‖Λ‖ ^ 2 * ‖η‖ ^ 2) := by nlinarith [sq_nonneg (‖Λ‖ * ‖η‖)]
    have := hb (ex (Λ η)) ((2 * (1 + ‖Λ‖ ^ 2 * ‖η‖ ^ 2)) ^ j) (ex_temp _) (by positivity) fun i hi x =>
      (ex_deriv _ i x).trans (((pow_le_pow_left₀ (norm_nonneg _) h1 i).trans (pow_le_pow_right₀ h0 hi)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x])))
    calc _ ≤ ‖a η‖ * ((2 * (1 + ‖Λ‖ ^ 2 * ‖η‖ ^ 2)) ^ j * C) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have e : SchwartzMap.smulLeftCLM ℂ φ g = f := by
    ext x
    have : f x = ∫ η, (a η • SchwartzMap.smulLeftCLM ℂ (ex (Λ η)) g) x :=
      (hf ((BoundedContinuousFunction.evalCLM ℂ x).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ X ℂ))).2
    simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply (ex_temp _), smul_eq_mul] at this
    rw [this, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, ha, ← integral_mul_const]
    congr 1
    funext η
    have : ch ⟪η, x⟫ = ex (Λ η) x := by
      change _ = Complex.exp (Complex.I * ((2 * Real.pi * ⟪η, x⟫ : ℝ) : ℂ))
      rw [ch]
      congr 1; push_cast; ring
    rw [this]; ring
  rw [e, (hf l).2]
  simp [h]
end PositivityTheory.ThKG.Loc.Bump
