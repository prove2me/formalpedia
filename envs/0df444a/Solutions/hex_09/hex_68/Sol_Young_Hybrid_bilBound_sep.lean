-- Prove2me | solution 1 for Young.Hybrid.bilBound_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:12.887068+00:00
-- url     : https://prove2.me/submissions/531d5bd6-db1e-4807-81db-ebce8ad4484a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Theorems.hex_ac.hex_2f.Thm_Young_Hybrid_BilBound_congr
import Theorems.hex_6d.hex_34.Thm_Young_Hybrid_BilBound_mono
import Theorems.hex_b1.hex_89.Thm_Young_Hybrid_bilBound_base
import Theorems.hex_38.hex_58.Thm_Young_Hybrid_bilBound_integral
import Theorems.hex_11.hex_3f.Thm_Young_Hybrid_bilBound_side
import Theorems.hex_db.hex_e1.Thm_Young_Hybrid_bilBound_smul
import Theorems.hex_ee.hex_ef.Thm_Young_Hybrid_bilBound_tsum
import Mathlib

/-!
# The separated kernel bound (Theorem 1.5, stage E2)

A kernel `(∫ e(v (t₂ - t₁)) F(v) dv) · Σ'_d e_d \bar ρ₁ ρ₂ · Σ_{c ∈ P} f(c) \bar Λ₁ Λ₂`, where the
first factor is the separated archimedean factor (`archSep`), the sum over `d` comes from expanding
Euler factors and the inner sum is bounded by the large sieve, satisfies
`BilBound (∫|F|) (Σ' E) F_c √D₁ √D₂` (`bilBound_sep`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate FourierTransform

namespace Young.Hybrid

variable {ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}



theorem continuous_ev2 : Continuous fun p : ℝ × ℝ ↦ ev p.1 p.2 := by
  unfold ev
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_fst.inner continuous_snd))

theorem continuous_ev (v : ℝ) : Continuous (ev v) :=
  continuous_ev2.comp (continuous_const.prodMk continuous_id)

theorem norm_ev (v t : ℝ) : ‖ev v t‖ = 1 := by unfold ev; simp [Circle.norm_coe]

theorem ev_sub (v t₁ t₂ : ℝ) : (𝐞 (inner ℝ v (t₂ - t₁)) : ℂ) = conj (ev v t₁) * ev v t₂ := by
  unfold ev
  rw [inner_sub_right, AddChar.map_sub_eq_div, Circle.coe_div, div_eq_inv_mul, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj]



end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate FourierTransform
open Young
open Young.Hybrid
variable {ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- **The separated kernel bound.** -/
theorem solution {α κ : Type*} [Countable α] (F : ℝ → ℂ) (hF : Integrable F)
    (hFc : Continuous F) (e : α → ℂ) {E : α → ℝ} (hE : Summable E) (he : ∀ d, ‖e d‖ ≤ E d)
    (ρ₁ : α → ι₁ → ℝ → ℂ) (ρ₂ : α → ι₂ → ℝ → ℂ) (hρ₁ : ∀ d j, Continuous (ρ₁ d j))
    (hρ₂ : ∀ d j, Continuous (ρ₂ d j)) (hρ₁1 : ∀ d j t, ‖ρ₁ d j t‖ ≤ 1)
    (hρ₂1 : ∀ d j t, ‖ρ₂ d j t‖ ≤ 1) (P : Finset κ) (f : κ → ℂ) {Fc : ℝ} (hFc0 : 0 ≤ Fc)
    (hf : ∀ c ∈ P, ‖f c‖ ≤ Fc) {Λ₁ : ι₁ → ℝ → κ → ℂ} {Λ₂ : ι₂ → ℝ → κ → ℂ}
    (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c) (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c)
    (hΛ₁1 : ∀ j t c, ‖Λ₁ j t c‖ ≤ 1) (hΛ₂1 : ∀ j t c, ‖Λ₂ j t c‖ ≤ 1) {D₁ D₂ : ℝ}
    (s₁ : SideSieve J₁ S₁ Λ₁ P D₁) (s₂ : SideSieve J₂ S₂ Λ₂ P D₂) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦
        (∫ v, 𝐞 (inner ℝ v (t₂ - t₁)) • F v) *
          ∑' d, e d * (conj (ρ₁ d j₁ t₁) * ρ₂ d j₂ t₂) *
            ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c))
      ((∫ v, ‖F v‖) * (∑' d, E d) * (Fc * Real.sqrt D₁ * Real.sqrt D₂)) := by
  set base : ι₁ → ℝ → ι₂ → ℝ → ℂ := fun j₁ t₁ j₂ t₂ ↦
    ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c) with hbase
  set Bc := Fc * Real.sqrt D₁ * Real.sqrt D₂ with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  set Sf := ∑ c ∈ P, ‖f c‖ with hSf
  have hbase_le : ∀ j₁ t₁ j₂ t₂, ‖base j₁ t₁ j₂ t₂‖ ≤ Sf := by
    intro j₁ t₁ j₂ t₂
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖f c‖ * (‖Λ₁ j₁ t₁ c‖ * ‖Λ₂ j₂ t₂ c‖) ≤ ‖f c‖ * (1 * 1) := by
          gcongr
          · exact hΛ₁1 _ _ _
          · exact hΛ₂1 _ _ _
      _ = ‖f c‖ := by ring
  have hbase_c : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ base j₁ p.1 j₂ p.2 := fun j₁ j₂ ↦
    continuous_finsetSum _ fun c _ ↦ continuous_const.mul
      ((Complex.continuous_conj.comp ((hΛ₁ j₁ c).comp continuous_fst)).mul
        ((hΛ₂ j₂ c).comp continuous_snd))
  have hSf0 : 0 ≤ Sf := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE0 : ∀ d, 0 ≤ E d := fun d ↦ (norm_nonneg _).trans (he d)
  -- the `d`-kernel at `v`
  set Kd : ℝ → α → ι₁ → ℝ → ι₂ → ℝ → ℂ := fun v d j₁ t₁ j₂ t₂ ↦
    (F v * e d) * (conj (ev v t₁ * ρ₁ d j₁ t₁) * (ev v t₂ * ρ₂ d j₂ t₂)) * base j₁ t₁ j₂ t₂
    with hKd
  have hKd_le : ∀ v d j₁ t₁ j₂ t₂, ‖Kd v d j₁ t₁ j₂ t₂‖ ≤ ‖F v‖ * E d * Sf := by
    intro v d j₁ t₁ j₂ t₂
    simp only [hKd, norm_mul, Complex.norm_conj, norm_ev, one_mul]
    have := hρ₁1 d j₁ t₁
    have := hρ₂1 d j₂ t₂
    have := hbase_le j₁ t₁ j₂ t₂
    have := he d
    calc ‖F v‖ * ‖e d‖ * (‖ρ₁ d j₁ t₁‖ * ‖ρ₂ d j₂ t₂‖) * ‖base j₁ t₁ j₂ t₂‖
        ≤ ‖F v‖ * E d * (1 * 1) * Sf := by
          gcongr
          all_goals first
            | exact mul_nonneg (mul_nonneg (norm_nonneg _) (hE0 d)) (by norm_num)
            | exact mul_nonneg (norm_nonneg _) (hE0 d)
      _ = _ := by ring
  have hKd_c : ∀ d j₁ j₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Kd p.1 d j₁ p.2.1 j₂ p.2.2 := by
    intro d j₁ j₂
    simp only [hKd]
    refine ((hFc.comp continuous_fst).mul continuous_const).mul ?_ |>.mul
      ((hbase_c j₁ j₂).comp continuous_snd)
    refine (Complex.continuous_conj.comp ?_).mul ?_
    · exact (continuous_ev2.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        ((hρ₁ d j₁).comp (continuous_fst.comp continuous_snd))
    · exact (continuous_ev2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
        ((hρ₂ d j₂).comp (continuous_snd.comp continuous_snd))
  -- the `v`-kernel
  set Kv : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ := fun v j₁ t₁ j₂ t₂ ↦ ∑' d, Kd v d j₁ t₁ j₂ t₂ with hKv
  have hsum : ∀ v j₁ t₁ j₂ t₂, Summable fun d ↦ Kd v d j₁ t₁ j₂ t₂ := fun v j₁ t₁ j₂ t₂ ↦
    Summable.of_norm_bounded ((hE.mul_left ‖F v‖).mul_right Sf)
      fun d ↦ hKd_le v d j₁ t₁ j₂ t₂
  have hKv_le : ∀ v j₁ t₁ j₂ t₂, ‖Kv v j₁ t₁ j₂ t₂‖ ≤ ‖F v‖ * (∑' d, E d) * Sf := by
    intro v j₁ t₁ j₂ t₂
    have hs : Summable fun d ↦ ‖F v‖ * E d * Sf := (hE.mul_left ‖F v‖).mul_right Sf
    refine (norm_tsum_le_tsum_norm ((hsum v j₁ t₁ j₂ t₂).norm)).trans ?_
    refine (Summable.tsum_le_tsum (fun d ↦ hKd_le v d j₁ t₁ j₂ t₂) (hsum v j₁ t₁ j₂ t₂).norm hs).trans
      (le_of_eq ?_)
    rw [tsum_mul_right, tsum_mul_left]
  -- the kernel as an integral over `v`
  have hK : ∀ j₁ t₁ j₂ t₂,
      (∫ v, 𝐞 (inner ℝ v (t₂ - t₁)) • F v) *
          ∑' d, e d * (conj (ρ₁ d j₁ t₁) * ρ₂ d j₂ t₂) * base j₁ t₁ j₂ t₂ =
        ∫ v, Kv v j₁ t₁ j₂ t₂ := by
    intro j₁ t₁ j₂ t₂
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [hKv, hKd]
    rw [← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    rw [Circle.smul_def, smul_eq_mul, ev_sub, map_mul]
    ring
  have hKvc : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Kv p.1 j₁ p.2.1 j₂ p.2.2 := by
    intro j₁ j₂
    rw [continuous_iff_continuousAt]
    intro p₀
    -- locally uniform bound in `v` via continuity of `F`
    obtain ⟨Mv, hMv⟩ : ∃ Mv, ∀ p ∈ Metric.closedBall p₀ 1, ‖F p.1‖ ≤ Mv := by
      have hcpt := isCompact_closedBall p₀ (1 : ℝ)
      obtain ⟨Mv, hMv⟩ := (hcpt.image (hFc.comp continuous_fst)).isBounded.exists_norm_le
      exact ⟨Mv, fun p hp ↦ hMv _ ⟨p, hp, rfl⟩⟩
    have hloc : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Kv p.1 j₁ p.2.1 j₂ p.2.2)
        (Metric.closedBall p₀ 1) := by
      refine continuousOn_tsum (fun d ↦ (hKd_c d j₁ j₂).continuousOn)
        ((hE.mul_left Mv).mul_right Sf) fun d p hp ↦ ?_
      refine (hKd_le p.1 d j₁ p.2.1 j₂ p.2.2).trans ?_
      have := hMv p hp
      gcongr
      exact hE0 d
    exact hloc.continuousAt (Metric.closedBall_mem_nhds p₀ one_pos)
  have hint := bilBound_integral (J₁ := J₁) (J₂ := J₂) (S₁ := S₁) (S₂ := S₂) Kv hK hKvc
    (G := fun v ↦ ‖F v‖ * (∑' d, E d) * Sf) ((hF.norm.mul_const _).mul_const _) hKv_le
    (B := fun v ↦ ‖F v‖ * (∑' d, E d) * Bc) ((hF.norm.mul_const _).mul_const _) ?_
  · refine hint.mono (le_of_eq ?_)
    rw [integral_mul_const, integral_mul_const]
  intro v
  -- per `v`: the `d`-sum
  have ht := bilBound_tsum (J₁ := J₁) (J₂ := J₂) (S₁ := S₁) (S₂ := S₂) (Kd v)
    (K := Kv v) (fun _ _ _ _ ↦ rfl) (fun d j₁ j₂ ↦ (hKd_c d j₁ j₂).comp
      (continuous_const.prodMk continuous_id))
    (G := fun d ↦ ‖F v‖ * E d * Sf) ((hE.mul_left ‖F v‖).mul_right Sf) (hKd_le v)
    (B := fun d ↦ ‖F v‖ * E d * Bc) ((hE.mul_left ‖F v‖).mul_right Bc) ?_
  · refine ht.mono (le_of_eq ?_)
    rw [tsum_mul_right, tsum_mul_left]
  intro d
  have hb := bilBound_base (J₁ := J₁) (J₂ := J₂) (S₁ := S₁) (S₂ := S₂) P f hFc0 hf hΛ₁ hΛ₂ s₁ s₂
  have hs := bilBound_side hb hBc0 (ρ₁ := fun j t ↦ ev v t * ρ₁ d j t)
    (ρ₂ := fun j t ↦ ev v t * ρ₂ d j t) (fun j ↦ (continuous_ev v).mul (hρ₁ d j))
    (fun j ↦ (continuous_ev v).mul (hρ₂ d j)) zero_le_one zero_le_one
    (fun j t ↦ by rw [norm_mul, norm_ev, one_mul]; exact hρ₁1 d j t)
    (fun j t ↦ by rw [norm_mul, norm_ev, one_mul]; exact hρ₂1 d j t)
    (T₁ := S₁) (T₂ := S₂) (fun _ _ h h' ↦ absurd h' h) (fun _ _ h h' ↦ absurd h' h)
  have hz := bilBound_smul (F v * e d) hs
  refine (hz.congr fun j₁ t₁ j₂ t₂ ↦ ?_).mono ?_
  · simp only [hKd, hbase]; ring
  · rw [norm_mul, one_mul, one_mul]
    have := he d
    have := norm_nonneg (F v)
    calc ‖F v‖ * ‖e d‖ * Bc ≤ ‖F v‖ * E d * Bc := by gcongr
      _ = _ := rfl
