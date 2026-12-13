-- Prove2me | solution 1 for MindUploadingTheory.mut33_scalar_delay_history_wellposed
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T10:56:47.600597+00:00
-- url     : https://prove2.me/submissions/5e97a9ec-2fab-43fb-ac45-ee73b37e15be

import Mathlib
import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter
namespace MindUploadingTheory

lemma mut_zero_deriv_const {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hf : ContinuousOn f (Icc a c)) (hd : ∀ t ∈ Ioo a c, HasDerivAt f 0 t) : f c = f a := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) hac hf hd
  have hne : c - a ≠ 0 := by linarith
  have h2 : (f c - f a) / (c - a) = 0 := h.symm
  rw [div_eq_zero_iff] at h2
  rcases h2 with h | h
  · linarith
  · exact absurd h hne

lemma mut_diff_unique (b τ : ℝ) (hτ : 0 ≤ τ) (d : ℝ → ℝ)
    (hd : ContinuousOn d (Ici (-τ))) (hder : ∀ t, 0 < t → HasDerivAt d (-b * d (t-τ)) t)
    (h0 : ∀ s ∈ Icc (-τ) 0, d s = 0) : ∀ t, -τ ≤ t → d t = 0 := by
  rcases hτ.eq_or_lt with h | h
  · subst h
    intro t ht
    have ht' : 0 ≤ t := by simpa using ht
    rcases ht'.eq_or_lt with h1 | h1
    · subst h1; exact h0 0 ⟨by simp, le_rfl⟩
    · have hc : ContinuousOn (fun s => d s * Real.exp (b*s)) (Icc 0 t) := by
        apply ContinuousOn.mul
        · exact hd.mono (by intro s hs; simp only [neg_zero, mem_Ici]; exact hs.1)
        · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (b*s)).continuousOn
      have := mut_zero_deriv_const h1 hc (by
        intro u hu
        have h2 : HasDerivAt (fun s => Real.exp (b*s)) (Real.exp (b*u) * (b*1)) u :=
          ((hasDerivAt_id u).const_mul b).exp
        have h3 := (hder u hu.1).mul h2
        refine h3.congr_deriv ?_
        simp
        ring)
      simp at this
      have h5 := h0 0 ⟨by simp, le_rfl⟩
      rw [h5] at this
      simpa [Real.exp_ne_zero] using this
  · have key : ∀ n : ℕ, ∀ t ∈ Icc (-τ) (n*τ), d t = 0 := by
      intro n
      induction n with
      | zero => intro t ht; exact h0 t (by simpa using ht)
      | succ n ih =>
        intro t ht
        by_cases hle : t ≤ n*τ
        · exact ih t ⟨ht.1, hle⟩
        · rw [not_le] at hle
          have hn0 : (0:ℝ) ≤ n*τ := by positivity
          have h1 : 0 < t := by linarith
          have hc : ContinuousOn d (Icc 0 t) :=
            hd.mono (by intro s hs; simp only [mem_Ici]; linarith [hs.1])
          have := mut_zero_deriv_const h1 hc (by
            intro u hu
            have h6 : d (u - τ) = 0 := by
              apply ih
              constructor
              · linarith [hu.1]
              · push_cast at ht; linarith [hu.2, ht.2]
            have := hder u hu.1
            rw [h6] at this
            simpa using this)
          rw [this]
          exact ih 0 ⟨by linarith, hn0⟩
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t/τ)
    rw [div_lt_iff₀ h] at hn
    exact key n t ⟨ht, hn.le⟩

noncomputable def mutX (b τ : ℝ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => φ (max (-τ) (min t 0))
  | n+1 => fun t => φ (max (-τ) (min t 0)) - b * ∫ s in (0:ℝ)..max t 0, mutX b τ φ n (s-τ)

lemma mutX_cont0 (τ : ℝ) (hτ : 0 ≤ τ) (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Continuous (fun t : ℝ => φ (max (-τ) (min t 0))) := by
  have := hφ.comp_continuous (f := fun t : ℝ => max (-τ) (min t 0)) (by fun_prop)
    (fun t => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  exact this

lemma mutX_cont (b τ : ℝ) (hτ : 0 ≤ τ) (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∀ n, Continuous (mutX b τ φ n) := by
  intro n
  induction n with
  | zero => exact mutX_cont0 τ hτ φ hφ
  | succ n ih =>
    have hi : Continuous (fun s => mutX b τ φ n (s-τ)) := ih.comp (continuous_id.sub continuous_const)
    have hp := intervalIntegral.continuous_primitive (fun a c => hi.intervalIntegrable (μ := MeasureTheory.volume) a c) 0
    have : Continuous (fun t : ℝ => ∫ s in (0:ℝ)..max t 0, mutX b τ φ n (s-τ)) :=
      hp.comp (continuous_id.max continuous_const)
    exact (mutX_cont0 τ hτ φ hφ).sub (continuous_const.mul this)

lemma mutX_deriv (b τ : ℝ) (hτ : 0 ≤ τ) (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (mutX b τ φ (n+1)) (-b * mutX b τ φ n (t-τ)) t := by
  have hi : Continuous (fun s => mutX b τ φ n (s-τ)) :=
    (mutX_cont b τ hτ φ hφ n).comp (continuous_id.sub continuous_const)
  have hF := (hi.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := (hF.const_mul b).const_sub (φ (max (-τ) (min (0:ℝ) 0)))
  have hev : (fun s => φ (max (-τ) (min (0:ℝ) 0)) - b * ∫ x in (0:ℝ)..s, mutX b τ φ n (x-τ))
      =ᶠ[nhds t] mutX b τ φ (n+1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0:ℝ) from ht)] with s hs
    have hs' : 0 < s := hs
    simp only [mutX]
    rw [max_eq_left hs'.le, min_eq_right hs'.le, min_self]
  exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq hev.symm


lemma mutX_stab (b τ : ℝ) (hτ : 0 ≤ τ) (φ : ℝ → ℝ) :
    ∀ n : ℕ, ∀ t, t ≤ n*τ → mutX b τ φ (n+1) t = mutX b τ φ n t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have : max t 0 = 0 := max_eq_right (by simpa using ht)
    simp [mutX, this]
  | succ n ih =>
    intro t ht
    simp only [mutX]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (le_max_right t 0)] at hs
    have h1 : s ≤ (↑(n+1):ℝ)*τ := le_trans hs.2 (max_le ht (by positivity))
    push_cast at h1
    exact ih (s-τ) (by linarith)

lemma mutX_Q (b τ : ℝ) (hτ : 0 ≤ τ) (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) (ht : t ≤ n*τ) :
    ∀ k, n ≤ k → mutX b τ φ k t = mutX b τ φ n t := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [mutX_stab b τ hτ φ k t (le_trans ht (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ)), ih]

lemma mutX_exists (b τ : ℝ) (hτ : 0 < τ) (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → ℝ, MUT_ScalarDelaySolution b τ x ∧ ∀ s ∈ Icc (-τ) 0, x s = φ s := by
  have hτ' := hτ.le
  let x : ℝ → ℝ := fun t => mutX b τ φ ⌈t/τ⌉₊ t
  have hN : ∀ t : ℝ, t ≤ (⌈t/τ⌉₊ : ℝ) * τ := by
    intro t
    have := Nat.le_ceil (t/τ)
    rwa [div_le_iff₀ hτ] at this
  have key : ∀ t : ℝ, ∀ n : ℕ, t ≤ n*τ → x t = mutX b τ φ n t := by
    intro t n hn
    show mutX b τ φ ⌈t/τ⌉₊ t = _
    rw [← mutX_Q b τ hτ' φ ⌈t/τ⌉₊ t (hN t) (max ⌈t/τ⌉₊ n) (le_max_left _ _),
      ← mutX_Q b τ hτ' φ n t hn (max ⌈t/τ⌉₊ n) (le_max_right _ _)]
  have hn : ∀ t : ℝ, ∃ n : ℕ, t < n*τ := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (t/τ)
    exact ⟨n, (div_lt_iff₀ hτ).1 hn⟩
  have hev : ∀ t : ℝ, ∀ n : ℕ, t < n*τ → x =ᶠ[nhds t] mutX b τ φ n := by
    intro t n htn
    filter_upwards [Iio_mem_nhds htn] with u hu
    exact key u n (le_of_lt hu)
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro t _
    obtain ⟨n, htn⟩ := hn t
    have : ContinuousAt (mutX b τ φ n) t := (mutX_cont b τ hτ' φ hφ n).continuousAt
    exact (this.congr (hev t n htn).symm).continuousWithinAt
  · intro t ht
    obtain ⟨n, htn⟩ := hn t
    cases n with
    | zero => simp at htn; linarith
    | succ m =>
      have hd := mutX_deriv b τ hτ' φ hφ m t ht
      have e : x (t-τ) = mutX b τ φ m (t-τ) := by
        apply key
        push_cast at htn
        linarith
      rw [← e] at hd
      exact hd.congr_of_eventuallyEq (hev t (m+1) htn)
  · intro s hs
    rw [key s 0 (by simpa using hs.2)]
    simp only [mutX]
    rw [min_eq_left hs.2, max_eq_right hs.1]


end MindUploadingTheory

theorem solution (b τ : ℝ) (hτ : 0 ≤ τ) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ x : ℝ → ℝ, MindUploadingTheory.MUT_ScalarDelaySolution b τ x ∧
      (∀ s ∈ Set.Icc (-τ) 0, x s = φ s) ∧
      ∀ y : ℝ → ℝ, MindUploadingTheory.MUT_ScalarDelaySolution b τ y →
        (∀ s ∈ Set.Icc (-τ) 0, y s = φ s) →
        ∀ t : ℝ, -τ ≤ t → y t = x t := by
  have hex : ∃ x : ℝ → ℝ, MindUploadingTheory.MUT_ScalarDelaySolution b τ x ∧
      ∀ s ∈ Set.Icc (-τ) 0, x s = φ s := by
    rcases hτ.eq_or_lt with h | h
    · subst h
      refine ⟨fun t => φ 0 * Real.exp (-b * max t 0), ⟨?_, ?_⟩, ?_⟩
      · exact (by fun_prop : Continuous fun t : ℝ => φ 0 * Real.exp (-b * max t 0)).continuousOn
      · intro t ht
        have h2 : HasDerivAt (fun s => Real.exp (-b*s)) (Real.exp (-b*t) * (-b*1)) t :=
          ((hasDerivAt_id t).const_mul (-b)).exp
        have h3 := h2.const_mul (φ 0)
        have hev : (fun s => φ 0 * Real.exp (-b*s)) =ᶠ[nhds t]
            (fun t => φ 0 * Real.exp (-b * max t 0)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (0:ℝ) from ht)] with s hs
          have hs' : 0 < s := hs
          simp [max_eq_left hs'.le]
        refine (h3.congr_deriv ?_).congr_of_eventuallyEq hev.symm
        simp [max_eq_left ht.le]
        ring
      · intro s hs
        have : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
        subst this
        simp
    · exact MindUploadingTheory.mutX_exists b τ h φ hφ
  obtain ⟨x, hx, hxφ⟩ := hex
  refine ⟨x, hx, hxφ, ?_⟩
  intro y hy hyφ
  have := MindUploadingTheory.mut_diff_unique b τ hτ (fun t => y t - x t)
    (hy.1.sub hx.1)
    (fun t ht => ((hy.2 t ht).sub (hx.2 t ht)).congr_deriv (by ring))
    (fun s hs => by simp [hyφ s hs, hxφ s hs])
  intro t ht
  have := this t ht
  linarith
