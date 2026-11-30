-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_proof_fb2ac658ccac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:48.829604+00:00
-- url     : https://prove2.me/submissions/9aa921a8-b956-4105-b093-033b72045e66

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
import Theorems.hex_a4.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_of_forall_cross_da3bcf925686
import Theorems.hex_cb.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_mem_iff_b5eda2e1cf5a
import Theorems.hex_4e.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_some_314bc9f089bd
import Theorems.hex_9e.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_rename_mem_33471d448a5b
import Theorems.hex_b7.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_aeval_rename_old_a1163f474e42
import Theorems.hex_25.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_eval_rename_old_180d0f3f635c
import Theorems.hex_eb.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_not_mem_rename_chartMon_1f35ceec46c1
import Theorems.hex_86.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_cross_mem_48998bffae96
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9f.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
import Theorems.hex_9f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528
import Theorems.hex_41.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_form_of_mem_chartRingZ_91d68050c7c5
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_46.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sub_b34a72b8a17a
import Theorems.hex_f6.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sum_154e68654664
import Theorems.hex_cc.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_exists_chart_9d1eb40238fb
import Theorems.hex_f5.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_secNormAt_eq_08a499518130
import Theorems.hex_b1.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_SectionCycle_cross_mem_b4bbd6c8875a
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open AddBlockIsometric
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace AddBlockIsometric
theorem _root_.solution : AddBlockIsometric.Statement := by
  intro K _ _ ι _ Ω _ _ y D A m N v B L hY hm hv hgen hBa hLa hLh hBh
  classical
  have hrel : IsRelevant (mCoordIdeal y) := hY.2.1.2.2
  obtain ⟨c₀, hc₀⟩ := SectionPointValue.exists_chart hrel
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨u, -, hu⟩ := hgen c₀ hc₀
    simp [h] at hu
  obtain ⟨e₀, δ₀, G₀, hG₀, hδ₀, hG₀v⟩ :=
    exists_chartForm y c₀ hc₀ (fun k => (m : ℤ) * A.a k) (hv j c₀ hc₀)
  have hrep₀ : IsRep y A.a m (v j) G₀ (chartMon c₀ e₀) :=
    ⟨δ₀, e₀, hG₀, homog_chartMon c₀ e₀, fun k => by linear_combination hδ₀ k, by rw [aeval_chartMon]; exact hG₀v⟩
  have hb := isBlockMap_oldV (ι := ι) N
  have hprod₀ : ∏ k, y ⟨k, c₀ k⟩ ^ e₀ k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc₀ k)
  refine ⟨X ⟨none, j⟩ * rename (oldV N) (chartMon c₀ e₀), rename (oldV N) G₀,
    Pi.single none 1 + Function.extend some e₀ 0, Function.extend some δ₀ 0,
    homog_mul (homog_X _) (Inter.rename_isMultiHomog hb (homog_chartMon c₀ e₀)),
    Inter.rename_isMultiHomog hb hG₀, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [mem_iff _ (homog_mul (homog_X _) (Inter.rename_isMultiHomog hb (homog_chartMon c₀ e₀))), map_mul, aeval_X,
      aeval_rename_old, aeval_chartMon]
    exact mul_ne_zero hj hprod₀
  ·
    rw [mem_iff _ (Inter.rename_isMultiHomog hb hG₀), aeval_rename_old, hG₀v]
    exact mul_ne_zero hj hprod₀
  ·
    intro k
    rw [hBa, hLa]
    cases k with
    | none =>
      simp [ReciprocityTheory.ChartRestriction.G.AI.I1.pullDeg, unitDeg]
    | some k =>
      simp only [Pi.add_apply, extend_some_some, ReciprocityTheory.ChartRestriction.G.AI.I1.pullDeg]
      have := hδ₀ k
      simp [unitDeg]
      linarith
  ·
    refine divCycle_eq_of_forall_cross _ fun W hWp hWr hPW => ?_
    have hWr' : ∀ k : K, ∃ i : ι k, (X ⟨some k, i⟩ : MRing (addIdx ι N)) ∉ W := fun k => hWr (some k)
    choose c hc using hWr'
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, (X ⟨none, i⟩ : MRing (addIdx ι N)) ∉ W := hWr none
    have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
      intro k h0
      apply hc k
      apply hPW
      have hX : (X ⟨k, c k⟩ : MRing ι) ∈ mCoordIdeal y :=
        (mem_iff y (homog_X _)).mpr (by rw [aeval_X]; exact h0)
      have := rename_mem v hX
      rwa [rename_X] at this
    choose Ns δs Gs hGs hδs hGsv using
      fun i => exists_chartForm y c hyc (fun k => (m : ℤ) * A.a k) (hv i c hyc)
    have hrep : ∀ i, IsRep y A.a m (v i) (Gs i) (chartMon c (Ns i)) := fun i =>
      ⟨δs i, Ns i, hGs i, homog_chartMon c _, fun k => by linear_combination hδs i k,
        by rw [aeval_chartMon]; exact hGsv i⟩
    refine ⟨X ⟨none, i₀⟩ * rename (oldV N) (chartMon c (Ns i₀)), rename (oldV N) (Gs i₀), ?_, ?_, ?_⟩
    · intro h
      rcases hWp.mem_or_mem h with h | h
      · exact hi₀ h
      · exact not_mem_rename_chartMon hc _ h
    · intro hG
      have hall : ∀ i, rename (oldV N) (Gs i) ∈ W := by
        intro i
        have hr := hPW (cross_mem (hrep i₀) (hrep i))
        have h2 : (X ⟨none, i⟩ : MRing (addIdx ι N)) * rename (oldV N) (chartMon c (Ns i)) *
            rename (oldV N) (Gs i₀) ∈ W := W.mul_mem_left _ hG
        have h3 := W.add_mem hr h2
        rw [sub_add_cancel] at h3
        rcases hWp.mem_or_mem h3 with h4 | h4
        · rcases hWp.mem_or_mem h4 with h5 | h5
          · exact absurd h5 hi₀
          · exact absurd h5 (not_mem_rename_chartMon hc _)
        · exact h4
      obtain ⟨u, hu, hsum⟩ := hgen c hyc
      have hsum' : ∑ i, u i * (v i * ∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k))) = 1 := hsum
      choose ε U hU hUv using fun i => exists_form_of_mem_chartRingZ y c hyc (hu i)
      obtain ⟨Dt, hle⟩ : ∃ Dt : K → ℕ, ∀ i k, ε i k + δs i k ≤ Dt k :=
        ⟨fun k => ∑ i, (ε i k + δs i k), fun i k =>
          Finset.single_le_sum (f := fun i => ε i k + δs i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
      have key : ∀ i, (∏ k, y ⟨k, c k⟩ ^ ε i k) * (∏ k, y ⟨k, c k⟩ ^ Ns i k) *
          (∏ k, y ⟨k, c k⟩ ^ (Dt k - (ε i k + δs i k))) =
            (∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k))) * ∏ k, y ⟨k, c k⟩ ^ Dt k := by
        intro i
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [← zpow_natCast, ← zpow_add₀ (hyc k)]
        congr 1
        have h1 := hδs i k
        have h2 := hle i k
        push_cast [Nat.cast_sub h2]
        linarith
      have hΦ : (∑ i, U i * Gs i * chartMon c (fun k => Dt k - (ε i k + δs i k))) - chartMon c Dt ∈
          mCoordIdeal y := by
        refine (mem_iff y (homog_sub (homog_sum _ fun i _ => homog_congr (homog_mul (homog_mul (hU i) (hGs i))
          (homog_chartMon c _)) fun k => ?_) (homog_chartMon c Dt))).mpr ?_
        · simp only [Pi.add_apply]
          have := hle i k
          omega
        · rw [map_sub, map_sum, aeval_chartMon, sub_eq_zero]
          calc ∑ i, aeval y (U i * Gs i * chartMon c (fun k => Dt k - (ε i k + δs i k)))
              = ∑ i, u i * (v i * ∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k))) * ∏ k, y ⟨k, c k⟩ ^ Dt k := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_mul, map_mul, hUv i, hGsv i, aeval_chartMon]
                calc (u i * ∏ k, y ⟨k, c k⟩ ^ ε i k) * (v i * ∏ k, y ⟨k, c k⟩ ^ Ns i k) *
                      ∏ k, y ⟨k, c k⟩ ^ (Dt k - (ε i k + δs i k))
                    = u i * v i * ((∏ k, y ⟨k, c k⟩ ^ ε i k) * (∏ k, y ⟨k, c k⟩ ^ Ns i k) *
                      (∏ k, y ⟨k, c k⟩ ^ (Dt k - (ε i k + δs i k)))) := by ring
                  _ = _ := by rw [key i]; ring
            _ = ∏ k, y ⟨k, c k⟩ ^ Dt k := by rw [← Finset.sum_mul, hsum', one_mul]
      have hΦW := hPW (rename_mem v hΦ)
      have hS : rename (oldV N) (∑ i, U i * Gs i * chartMon c (fun k => Dt k - (ε i k + δs i k))) ∈ W := by
        rw [map_sum]
        exact W.sum_mem fun i _ => by
          rw [map_mul, map_mul]
          exact W.mul_mem_right _ (W.mul_mem_left _ (hall i))
      have hT := W.sub_mem hS hΦW
      rw [map_sub, sub_sub_cancel] at hT
      exact not_mem_rename_chartMon hc Dt hT
    · exact cross_mem hrep₀ (hrep i₀)
  ·
    intro z hz
    have hzo : basePart₂ z ∈ mcPts (mCoordIdeal y) := by
      refine ⟨fun k => hz.1 (some k), fun F hF => ?_⟩
      have h1 := hz.2 _ (rename_mem v hF)
      rwa [eval_rename_old] at h1
    have hval := val_spec (hv j) hzo hrep₀
    have hsec := secNormAt_eq (hv j) hzo
    have hB := hBh z hz j
    have hA := A.pos _ hzo.1
    rw [hLh z, map_mul, map_mul, eval_rename_old, eval_rename_old, hval, map_X, eval_X]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hA.le, ← hsec,
      ← hB]
    ring
end AddBlockIsometric
end GroundTheory.Heights₂.Heights.HilbertSamuel
