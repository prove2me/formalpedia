-- Prove2me | solution 1 for CSSNearGV.Amplification.threshold_convergence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:13:07.08862+00:00
-- url     : https://prove2.me/submissions/9ca4cc6b-ab24-4d6e-bebd-9be17fd65e1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_98.Def_CSSNearGV_Amplification_Estimates
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Theorems.hex_ac.hex_c5.Thm_CSSNearGV_Amplification_spectral_facts
import Theorems.hex_fa.hex_a6.Thm_CSSNearGV_Amplification_eventually_zero
import Theorems.hex_aa.hex_50.Thm_CSSNearGV_Amplification_threshold_upper

section
open scoped BigOperators
noncomputable section

namespace CSSNearGV.Amplification.Dev

theorem entropy_eq (p : ℝ) : entropy p = Real.binEntropy p / Real.log 2 := by
  unfold entropy WildeQIT.binaryEntropy Real.binEntropy
  simp only [Real.logb, Real.log_inv]
  ring

theorem entropy_cont : Continuous entropy := by
  have : entropy = fun p => Real.binEntropy p / Real.log 2 := funext entropy_eq
  rw [this]
  exact Real.binEntropy_continuous.div_const _

theorem entropy_strictMonoOn : StrictMonoOn entropy (Set.Icc (0:ℝ) 2⁻¹) := by
  have : entropy = fun p => Real.binEntropy p / Real.log 2 := funext entropy_eq
  rw [this]
  intro a ha b hb hab
  have := Real.binEntropy_strictMonoOn ha hb hab
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right this h2

theorem entropy_zero : entropy 0 = 0 := by simp [entropy_eq]
theorem entropy_half : entropy (1/2) = 1 := by
  rw [entropy_eq]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [one_div, Real.binEntropy_eq_log_two.2 rfl]
  field_simp

theorem gv_facts (s : ℕ) (hs : 2 ≤ s) :
    gv s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropy (gv s) = 1 / (s : ℝ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) → t = gv s) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0:ℝ) < 1 / s := by positivity
  have hle : 1 / (s:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  -- existence
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) := by
    have := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num) entropy_cont.continuousOn
    have h1 : 1 / (s:ℝ) ∈ Set.Icc (entropy 0) (entropy (1/2)) := by
      rw [entropy_zero, entropy_half]; exact ⟨hpos.le, hle⟩
    exact this h1
  have huniq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) →
      ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), entropy u = 1 / (s : ℝ) → t = u := by
    intro t ht he u hu hue
    have := entropy_strictMonoOn.injOn
      (by simpa [one_div] using ht) (by simpa [one_div] using hu) (he.trans hue.symm)
    exact this
  obtain ⟨t0, ht0, he0⟩ := hex
  have hset : {δ : ℝ | δ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropy δ = 1 / (s : ℝ)} = {t0} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hue⟩; exact (huniq t0 ht0 he0 u hu hue).symm
    · rintro rfl; exact ⟨ht0, he0⟩
  have hg : gv s = t0 := by unfold gv; rw [hset]; simp
  rw [hg]
  exact ⟨ht0, he0, fun t ht he => huniq t ht he t0 ht0 he0⟩

end CSSNearGV.Amplification.Dev
end
end

section
open scoped BigOperators
noncomputable section

namespace CSSNearGV.Amplification

theorem chk_threshold_convergence (s : ℕ) (hs : 2 ≤ s) (he : Even s) :
  gv s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropy (gv s) = 1 / (s : ℝ) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), entropy t = 1 / (s : ℝ) → t = gv s) ∧
  Filter.Tendsto (delta s) Filter.atTop (nhds (gv s)) := by
  obtain ⟨h1, h2, h3⟩ := Dev.gv_facts s hs
  refine ⟨h1, h2, h3, ?_⟩
  have hSF := spectral_facts s hs he
  have hmono : Monotone (delta s) := monotone_nat_of_le_succ fun m => by
    simpa using hSF.2.1 (m+1) (by omega) |>.2
  have hgvpos : 0 < gv s := by
    rcases h1.1.eq_or_lt with h | h
    · exfalso
      have : entropy (gv s) = 0 := by rw [← h]; exact Dev.entropy_zero
      rw [h2] at this
      have : (0:ℝ) < 1 / s := by
        have : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
        positivity
      linarith
    · exact h
  have hbdd : ∀ m, BddAbove (zeroInterval s m) := fun m => ⟨1/2, fun x hx => hx.2.1.le⟩
  have hup : ∀ m, delta s m ≤ gv s := fun m => threshold_upper s hs he m
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower
    set δ := max a 0 + (gv s - max a 0) / 2 with hδ
    have hlt : max a 0 < gv s := max_lt ha hgvpos
    have hδ0 : 0 < δ := by
      have : 0 ≤ max a 0 := le_max_right _ _
      have : 0 < (gv s - max a 0) / 2 := by linarith
      linarith [le_max_right a 0]
    have hδg : δ < gv s := by have : 0 < (gv s - max a 0) / 2 := by linarith
                              linarith
    have haδ : a < δ := by
      have : 0 < (gv s - max a 0) / 2 := by linarith
      linarith [le_max_left a 0]
    obtain ⟨m0, hm0⟩ := eventually_zero s hs he δ hδ0.le hδg
    have hmem : δ ∈ zeroInterval s m0 := by
      refine ⟨hδ0.le, by linarith [h1.2], fun γ hγ => ?_⟩
      have hp := (hSF.1 m0).2.2.1
      have : shapeA s m0 γ ≤ shapeA s m0 δ :=
        hp ⟨hγ.1, by linarith [hγ.2, h1.2]⟩ ⟨hδ0.le, by linarith [h1.2]⟩ hγ.2
      linarith
    have hδd : δ ≤ delta s m0 := le_csSup (hbdd m0) hmem
    filter_upwards [Filter.eventually_ge_atTop m0] with m hm
    exact lt_of_lt_of_le haδ (hδd.trans (hmono hm))
  · exact Filter.Eventually.of_forall fun m => lt_of_le_of_lt (hup m) hb

end CSSNearGV.Amplification
end
end

theorem solution : type_of% @CSSNearGV.Amplification.chk_threshold_convergence := @CSSNearGV.Amplification.chk_threshold_convergence
