-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_eigen_of_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:43.550021+00:00
-- url     : https://prove2.me/submissions/1649d6e4-39ca-4447-be6b-1a81fe919bef

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_4e.hex_83.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_frobCirc
import Theorems.hex_9a.hex_52.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_resCirc
import Theorems.hex_3a.hex_1d.Thm_GroundTheory_PAdicHodge_WAFrac_piE_eq_natCast
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_coeAnn_sub
import Theorems.hex_08.hex_ef.Thm_GroundTheory_PAdicHodge_WAFrac_annIoc_annOut
import Theorems.hex_58.hex_73.Thm_GroundTheory_PAdicHodge_WAFrac_annIoc_annIn
import Theorems.hex_f4.hex_25.Thm_GroundTheory_PAdicHodge_WAFrac_frobCirc_toAnn
import Theorems.hex_d8.hex_34.Thm_GroundTheory_PAdicHodge_WAFrac_resCirc_toAnn
import Theorems.hex_80.hex_8e.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_natCast_p_circ
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res
import Theorems.hex_e5.hex_eb.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_eigen_of_approx
import Theorems.hex_af.hex_e3.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_add_le
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_0b.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_neg
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_51.hex_5c.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_pow
import Theorems.hex_e8.hex_e8.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_comm
import Theorems.hex_8e.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le
import Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
import Theorems.hex_f2.hex_b8.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_annNorm_sub
import Theorems.hex_b4.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_coeAnn_near
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
set_option maxHeartbeats 3200000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (N : ℕ) (Y : (𝓣).Ann ρ1 (inRad p ρ1))
    (hY : (𝓣).annNorm _ _ (circRad p ρ1)
      (frobCirc p ρ1 Y - (p : (𝓣).Ann _ _) ^ N * resCirc p ρ1 Y) = 0) :
    ∃ g : (𝓣).RobbaExt ρ1, (𝔽).extFrob ρ1 g = (p : (𝓣).RobbaExt _) ^ N *
        (𝓣).res ((𝔽).powRadius_le_self ρ1) g ∧ (𝓣).toAnn ρ1 (inRad p ρ1) g = Y := by
  choose U hU using fun J : ℕ => (𝓣).exists_coeAnn_near Y (Nat.one_div_pos_of_nat (n := J))
  set u : ℕ → (𝓣).RobbaExt ρ1 := fun J => (U J : (𝓣).RobbaExt ρ1) with hudef
  have hdiff : ∀ (r : AnnRad ρ1 (inRad p ρ1)) (J K : ℕ), (𝓣).extNorm ρ1 (annIoc r) (u J - u K) ≤
      max (1 / ((J : ℝ) + 1)) (1 / ((K : ℝ) + 1)) := by
    intro r J K
    rw [hudef, ← annNorm_coeAnn_sub]
    have e : (𝓣).coeAnn (U J) - (𝓣).coeAnn (U K) = -(Y - (𝓣).coeAnn (U J)) + (Y - (𝓣).coeAnn (U K)) := by
      ring
    rw [e]
    refine ((𝓣).annNorm_add_le r _ _).trans (max_le_max ?_ (hU K r).le)
    rw [(𝓣).annNorm_neg]; exact (hU J r).le
  have hcau : ∀ r : AnnRad ρ1 (inRad p ρ1), ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀,
      (𝓣).extNorm ρ1 (annIoc r) (u J - u K) ≤ ε := by
    intro r ε hε
    obtain ⟨J₀, hJ₀⟩ := exists_nat_one_div_lt hε
    refine ⟨J₀, fun J hJ K hK => (hdiff r J K).trans (max_le ?_ ?_)⟩
    · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hJ 1)).trans hJ₀.le
    · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hK 1)).trans hJ₀.le

  have hD : ∀ J, (𝓣).extNorm (circ p ρ1) (topRad _)
      ((𝔽).extFrob ρ1 (u J) - (𝓣).piE ((𝔽).powRadius ρ1) ^ N * (𝓣).res ((𝔽).powRadius_le_self ρ1) (u J)) ≤
        1 / ((J : ℝ) + 1) := by
    intro J
    have hJ1 : 1 / ((J : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    rw [piE_eq_natCast]
    have e1 := (𝓣).annNorm_toAnn (circRad p ρ1)
      ((𝔽).extFrob ρ1 (u J) - (p : (𝓣).RobbaExt _) ^ N * (𝓣).res ((𝔽).powRadius_le_self ρ1) (u J))
    have hioc : annIoc (circRad p ρ1) = topRad (circ p ρ1) := rfl
    rw [hioc] at e1
    rw [← e1, map_sub, map_mul, map_pow, map_natCast, ← frobCirc_toAnn, ← resCirc_toAnn, hudef,
      (𝓣).toAnn_coe]
    set c := (𝓣).coeAnn (σ0 := inRad p ρ1) (U J)
    have e2 : frobCirc p ρ1 c - (p : (𝓣).Ann _ _) ^ N * resCirc p ρ1 c =
        (frobCirc p ρ1 (c - Y) - (p : (𝓣).Ann _ _) ^ N * resCirc p ρ1 (c - Y)) +
          (frobCirc p ρ1 Y - (p : (𝓣).Ann _ _) ^ N * resCirc p ρ1 Y) := by
      rw [map_sub, map_sub]; ring
    rw [e2]
    refine ((𝓣).annNorm_add_le _ _ _).trans (max_le ?_ (by rw [hY]; positivity))
    refine ((𝓣).annNorm_sub_le _ _ _).trans (max_le ?_ ?_)
    · rw [annNorm_frobCirc, (𝓣).annNorm_sub_comm]
      exact (pow_le_of_le_one ((𝓣).annNorm_nonneg _ _) ((hU J _).le.trans hJ1) hp.out.ne_zero).trans
        (hU J _).le
    · rw [(𝓣).annNorm_mul, (𝓣).annNorm_pow, annNorm_natCast_p_circ, annNorm_resCirc, (𝓣).annNorm_sub_comm]
      refine (mul_le_of_le_one_left ((𝓣).annNorm_nonneg _ _) ?_).trans (hU J _).le
      exact pow_le_one₀ (pow_nonneg ρ1.2.1.le p) (pow_le_one₀ ρ1.2.1.le ρ1.2.2.le)
  have hsmall : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, (𝓣).extNorm ((𝔽).powRadius ρ1) (topRad _)
      ((𝔽).extFrob ρ1 (u J) - (𝓣).piE ((𝔽).powRadius ρ1) ^ N * (𝓣).res ((𝔽).powRadius_le_self ρ1) (u J))
        ≤ ε := by
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := exists_nat_one_div_lt hε
    refine ⟨J₀, fun J hJ => (hD J).trans ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hJ 1)).trans hJ₀.le
  obtain ⟨g, hg, hgeq⟩ := TeichLift.TeichFrob.exists_eigen_of_approx (F := 𝔽) (by rw [frob_a]; exact one_pos)
    N u (hcau (annOut ρ1 (inRad p ρ1))) (hcau (annIn ρ1 (inRad p ρ1))) hsmall
  refine ⟨g, by rw [hgeq, piE_eq_natCast], ?_⟩
  refine (𝓣).eq_of_annNorm_sub ?_ ?_
  all_goals
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ((𝓣).annNorm_nonneg _ _)
    rw [zero_add]
    obtain ⟨J₁, hJ₁⟩ := hg ε hε
    obtain ⟨J₂, hJ₂⟩ := exists_nat_one_div_lt hε
    set J := max J₁ J₂
    have e : (𝓣).toAnn ρ1 (inRad p ρ1) g - Y = ((𝓣).toAnn ρ1 (inRad p ρ1) g - (𝓣).coeAnn (U J)) +
        -(Y - (𝓣).coeAnn (U J)) := by ring
    rw [e]
    refine ((𝓣).annNorm_add_le _ _ _).trans (max_le ?_ ?_)
  · rw [← (𝓣).toAnn_coe, ← map_sub, (𝓣).annNorm_toAnn, annIoc_annIn]
    exact (hJ₁ J (le_max_left _ _)).2
  · rw [(𝓣).annNorm_neg]
    refine (hU J _).le.trans ((one_div_le_one_div_of_le (by positivity) ?_).trans hJ₂.le)
    exact_mod_cast Nat.add_le_add_right (le_max_right J₁ J₂) 1
  · rw [← (𝓣).toAnn_coe, ← map_sub, (𝓣).annNorm_toAnn, annIoc_annOut]
    exact (hJ₁ J (le_max_left _ _)).1
  · rw [(𝓣).annNorm_neg]
    refine (hU J _).le.trans ((one_div_le_one_div_of_le (by positivity) ?_).trans hJ₂.le)
    exact_mod_cast Nat.add_le_add_right (le_max_right J₁ J₂) 1
end GroundTheory.PAdicHodge.WAFrac
