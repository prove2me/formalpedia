-- Prove2me | solution 1 for StochGameMemory.lamLog_value_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:34:39.085425+00:00
-- url     : https://prove2.me/submissions/762e8ab9-16fe-4604-8a81-c45a26184975

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML

open Filter Topology Asymptotics
namespace StochGameMemory.LamLogPf
theorem log_ge_one {s : ℝ} (hs : Real.exp 1 ≤ s) : 1 ≤ Real.log s := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos 1) hs
  rw [Real.le_log_iff_exp_le hs0]; exact hs
theorem eventually_small (β C lam₁ A g : ℝ) (hβ : 0 < β) (hC : 0 < C) (hlam₁ : 0 < lam₁)
    (hA : 0 < A) (hg : 1 ≤ g) :
    ∃ S : ℝ, Real.exp 1 ≤ S ∧ ∀ s : ℝ, S ≤ s →
      0 < lamLog s ∧ lamLog s < lam₁ ∧ C * lamLog s ^ β * Real.log (g ^ 2 * s) ^ 2 ≤ A := by
  set δ := min 1 (A / (4 * C))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : δ ^ 2 ≤ A / (4 * C) := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ A / (4 * C) := min_le_right _ _
    nlinarith
  have hbd := (isLittleO_log_rpow_atTop (r := β / 2) (by positivity)).bound hδ
  obtain ⟨S1, hS1⟩ := Filter.eventually_atTop.mp hbd
  refine ⟨max (max (Real.exp 1) (g ^ 2)) (max S1 (1 / lam₁ + 1)), le_trans (le_max_left _ _)
    (le_max_left _ _), ?_⟩
  intro s hs
  have hse : Real.exp 1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsg : g ^ 2 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hsS1 : S1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hslam : 1 / lam₁ + 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos 1) hse
  have hL1 : 1 ≤ Real.log s := log_ge_one hse
  have hlampos : 0 < lamLog s := by unfold lamLog; positivity
  have hlamle : lamLog s ≤ 1 / s := by
    unfold lamLog
    apply one_div_le_one_div_of_le hs0
    have h1 : 1 ≤ Real.log s ^ 2 := by nlinarith
    exact le_mul_of_one_le_right hs0.le h1
  refine ⟨hlampos, ?_, ?_⟩
  · refine lt_of_le_of_lt hlamle ?_
    rw [div_lt_iff₀ hs0]
    have : 1 / lam₁ < s := by linarith
    rw [div_lt_iff₀ hlam₁] at this; linarith
  · have hg0 : 0 < g := by linarith
    have hlogg : 0 ≤ Real.log g := Real.log_nonneg hg
    have hlog2 : Real.log (g ^ 2 * s) = 2 * Real.log g + Real.log s := by
      rw [Real.log_mul (by positivity) hs0.ne', Real.log_pow]; push_cast; ring
    have hloggs : 2 * Real.log g ≤ Real.log s := by
      have := Real.log_le_log (by positivity) hsg
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hL2 : Real.log (g ^ 2 * s) ^ 2 ≤ 4 * Real.log s ^ 2 := by
      rw [hlog2]; nlinarith
    have hrp : lamLog s ^ β ≤ (s ^ β)⁻¹ := by
      calc lamLog s ^ β ≤ (1 / s) ^ β := Real.rpow_le_rpow hlampos.le hlamle hβ.le
        _ = (s ^ β)⁻¹ := by rw [one_div, Real.inv_rpow hs0.le]
    have hlogbd := hS1 s hsS1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.log s),
      abs_of_nonneg (Real.rpow_nonneg hs0.le _)] at hlogbd
    have hsq : (s ^ (β / 2)) ^ 2 = s ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hlog_sq : Real.log s ^ 2 ≤ δ ^ 2 * s ^ β := by
      have h0 : 0 ≤ Real.log s := by linarith
      calc Real.log s ^ 2 ≤ (δ * s ^ (β / 2)) ^ 2 := pow_le_pow_left₀ h0 hlogbd 2
        _ = δ ^ 2 * s ^ β := by rw [mul_pow, hsq]
    have hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs0 β
    have hlb0 : 0 ≤ lamLog s ^ β := Real.rpow_nonneg hlampos.le β
    calc C * lamLog s ^ β * Real.log (g ^ 2 * s) ^ 2
        ≤ C * (s ^ β)⁻¹ * (4 * (δ ^ 2 * s ^ β)) := by
          gcongr
          exact le_trans hL2 (by linarith)
      _ = 4 * C * δ ^ 2 := by field_simp
      _ ≤ 4 * C * (A / (4 * C)) := by gcongr
      _ = A := by field_simp
theorem lamLog_main {Z : Type*} (w : ℝ → Z → ℝ) (V : Z → ℝ) (β C lam₁ : ℝ)
    (hβ : 0 < β) (hC : 0 < C) (hlam₁ : 0 < lam₁)
    (hw : ∀ lam : ℝ, 0 < lam → lam < lam₁ → ∀ z, |w lam z - V z| ≤ C * lam ^ β)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ M : ℝ, M₁ ≤ M →
      (∀ (k : ℕ) (z : Z), |w (lamLog (sOf ε M k)) z - w (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) ∧
      (∀ z, V z - ε / 8 ≤ w (lamLog M) z - 1 / Real.log M) := by
  set γ := gammaEps ε with hγdef
  have hγ1 : γ - 1 = ε / 9 := by simp only [γ, gammaEps]; ring
  have hγ : 1 ≤ γ := by linarith
  set A := ε * (γ - 1) / 64
  have hA : 0 < A := by simp only [A]; rw [hγ1]; positivity
  obtain ⟨S, hSe, hS⟩ := eventually_small β C lam₁ A γ hβ hC hlam₁ hA hγ
  have hS0 : 0 < S := lt_of_lt_of_le (Real.exp_pos 1) hSe
  refine ⟨max S (Real.exp (16 / ε)), lt_of_lt_of_le hS0 (le_max_left _ _), ?_⟩
  intro M hM
  have hMS : S ≤ M := le_trans (le_max_left _ _) hM
  have hM0 : 0 < M := lt_of_lt_of_le hS0 hMS
  have key : ∀ s : ℝ, S ≤ s → ∀ t : ℝ, Real.exp 1 ≤ t → t ≤ γ ^ 2 * s →
      ∀ z, |w (lamLog s) z - V z| ≤ A / Real.log t ^ 2 := by
    intro s hs t ht1 ht2 z
    obtain ⟨hp, hl, hsm⟩ := hS s hs
    have hs0 : 0 < s := lt_of_lt_of_le hS0 hs
    have hlt : 1 ≤ Real.log t := log_ge_one ht1
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht1
    have hlog : Real.log t ≤ Real.log (γ ^ 2 * s) := Real.log_le_log ht0 ht2
    have hsq : Real.log t ^ 2 ≤ Real.log (γ ^ 2 * s) ^ 2 := pow_le_pow_left₀ (by linarith) hlog 2
    have h1 := hw (lamLog s) hp hl z
    rw [le_div_iff₀ (by positivity)]
    have hb0 : 0 ≤ C * lamLog s ^ β := by have := Real.rpow_nonneg hp.le β; positivity
    calc |w (lamLog s) z - V z| * Real.log t ^ 2 ≤ C * lamLog s ^ β * Real.log t ^ 2 := by
          gcongr
      _ ≤ C * lamLog s ^ β * Real.log (γ ^ 2 * s) ^ 2 := by gcongr
      _ ≤ A := hsm
  have hsk : ∀ k : ℕ, M ≤ sOf ε M k := fun k => by
    unfold sOf; exact le_mul_of_one_le_left hM0.le (one_le_pow₀ hγ)
  refine ⟨fun k z => ?_, fun z => ?_⟩
  · set s := sOf ε M k
    have hs1 : sOf ε M (k + 1) = γ * s := by simp only [s, sOf, γ]; ring
    have hsS : S ≤ s := le_trans hMS (hsk k)
    have hs0 : 0 < s := lt_of_lt_of_le hS0 hsS
    have ht1 : Real.exp 1 ≤ γ * s := le_trans hSe (le_trans hsS (le_mul_of_one_le_left hs0.le hγ))
    have hγs : γ * s ≤ γ ^ 2 * s := by
      apply mul_le_mul_of_nonneg_right _ hs0.le; nlinarith
    have e1 := key s hsS (γ * s) ht1 hγs z
    have hsS' : S ≤ γ * s := le_trans hsS (le_mul_of_one_le_left hs0.le hγ)
    have e2 := key (γ * s) hsS' (γ * s) ht1
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hγ)) z
    rw [hs1]
    have : ε * (γ - 1) / (32 * Real.log (γ * s) ^ 2) = A / Real.log (γ * s) ^ 2 + A / Real.log (γ * s) ^ 2 := by
      simp only [A]; field_simp; ring
    rw [this]
    calc |w (lamLog s) z - w (lamLog (γ * s)) z|
        = |(w (lamLog s) z - V z) - (w (lamLog (γ * s)) z - V z)| := by ring_nf
      _ ≤ |w (lamLog s) z - V z| + |w (lamLog (γ * s)) z - V z| := abs_sub _ _
      _ ≤ _ := add_le_add e1 e2
  · have hMe : Real.exp 1 ≤ M := le_trans hSe hMS
    have e1 := key M hMS M hMe (le_mul_of_one_le_left hM0.le (one_le_pow₀ hγ)) z
    have hlogM : 1 ≤ Real.log M := log_ge_one hMe
    have hA16 : A ≤ ε / 16 := by
      simp only [A]; rw [hγ1]; nlinarith
    have hAL : A / Real.log M ^ 2 ≤ A := by
      apply div_le_self hA.le; nlinarith
    have hlog16 : 16 / ε ≤ Real.log M := by
      rw [Real.le_log_iff_exp_le hM0]; exact le_trans (le_max_right _ _) hM
    have hinv : 1 / Real.log M ≤ ε / 16 := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hε0] at hlog16; linarith
    have := (abs_le.mp e1).1
    linarith
end StochGameMemory.LamLogPf


open StochGameMemory
theorem solution {Z : Type*} (w : ℝ → Z → ℝ) (V : Z → ℝ) (β C lam₁ : ℝ)
    (hβ : 0 < β) (hC : 0 < C) (hlam₁ : 0 < lam₁)
    (hw : ∀ lam : ℝ, 0 < lam → lam < lam₁ → ∀ z, |w lam z - V z| ≤ C * lam ^ β)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ M : ℝ, M₁ ≤ M →
      (∀ (k : ℕ) (z : Z), |w (lamLog (sOf ε M k)) z - w (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) ∧
      (∀ z, V z - ε / 8 ≤ w (lamLog M) z - 1 / Real.log M) :=
  StochGameMemory.LamLogPf.lamLog_main w V β C lam₁ hβ hC hlam₁ hw ε hε0 hε1
