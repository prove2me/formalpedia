-- Prove2me | solution 1 for BramsonQueueing.Fluid.proposition_4_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:48.77907+00:00
-- url     : https://prove2.me/submissions/abe95306-bf68-40aa-be81-8e9f495975ce

import Mathlib
import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

namespace BQ3_P12

open Filter Set Topology

theorem aa_lemma {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (B : ℝ)
    (f : ℕ → ℝ → E)
    (hL : ∀ n t s, 0 ≤ t → 0 ≤ s → ‖f n t - f n s‖ ≤ |t - s|)
    (h0 : ∀ n, ‖f n 0‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → E,
      (∀ t s, 0 ≤ t → 0 ≤ s → ‖g t - g s‖ ≤ |t - s|) ∧
      ∀ R, 0 ≤ R → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) R, ‖f (φ n) t - g t‖ < ε := by

  let F : ℕ → (ℚ → E) := fun n q => f n |(q:ℝ)|
  have hbd : ∀ n (q : ℚ), ‖F n q‖ ≤ B + |(q:ℝ)| := by
    intro n q
    have h1 := hL n |(q:ℝ)| 0 (abs_nonneg _) le_rfl
    have h2 := h0 n
    have : ‖f n |(q:ℝ)|‖ ≤ ‖f n |(q:ℝ)| - f n 0‖ + ‖f n 0‖ := by
      have := norm_add_le (f n |(q:ℝ)| - f n 0) (f n 0)
      simpa using this
    simp only [F]
    rw [sub_zero, abs_abs] at h1
    linarith
  have hK : IsCompact (Set.pi univ (fun q : ℚ => Metric.closedBall (0:E) (B + |(q:ℝ)|))) :=
    isCompact_univ_pi (fun q => isCompact_closedBall _ _)
  have hmem : ∀ n, F n ∈ Set.pi univ (fun q : ℚ => Metric.closedBall (0:E) (B + |(q:ℝ)|)) := by
    intro n q _
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd n q
  obtain ⟨G, -, φ, hφ, hconv⟩ := hK.tendsto_subseq hmem
  have hq : ∀ q : ℚ, Tendsto (fun n => f (φ n) |(q:ℝ)|) atTop (𝓝 (G q)) := by
    intro q
    have := ((continuous_apply q).tendsto G).comp hconv
    exact this

  have hUC : ∀ R, 0 ≤ R → ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc (0:ℝ) R,
      ‖f (φ n) t - f (φ m) t‖ < ε := by
    intro R hR ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
    have hMpos : (0:ℝ) < M := lt_trans (by positivity) hM
    have hM1 : 1 / (M:ℝ) < ε / 4 := by
      rw [div_lt_div_iff₀ hMpos (by norm_num)]
      have := (div_lt_iff₀ hε).1 hM
      linarith
    have hev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (⌊R * M⌋₊ + 1),
        ‖f (φ n) |(((i:ℚ) / M : ℚ) : ℝ)| - G ((i:ℚ) / M)‖ < ε / 4 := by
      rw [eventually_all_finset]
      intro i _
      have := (hq ((i:ℚ) / M))
      exact (tendsto_iff_norm_sub_tendsto_zero.1 this).eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn m hm t ht => ?_⟩
    set i := ⌊t * M⌋₊ with hi
    have ht0 : 0 ≤ t := ht.1
    have hi_mem : i ∈ Finset.range (⌊R * M⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right ht.2 hMpos.le)
    have hqv : ((((i:ℚ) / M : ℚ)) : ℝ) = (i:ℝ) / M := by push_cast; ring
    have hq0 : (0:ℝ) ≤ (i:ℝ) / M := by positivity
    have hqt : |t - (i:ℝ) / M| < ε / 4 := by
      have h1 : (i:ℝ) ≤ t * M := Nat.floor_le (by positivity)
      have h2 : t * M < i + 1 := Nat.lt_floor_add_one _
      have h1' : (i:ℝ) / M ≤ t := by rw [div_le_iff₀ hMpos]; exact h1
      have h2' : t < (i:ℝ) / M + 1 / M := by
        rw [← add_div, lt_div_iff₀ hMpos]; exact h2
      rw [abs_lt]; constructor <;> linarith
    have e1 := hN n hn i hi_mem
    have e2 := hN m hm i hi_mem
    rw [hqv, abs_of_nonneg hq0] at e1 e2
    have l1 := hL (φ n) t ((i:ℝ) / M) ht0 hq0
    have l2 := hL (φ m) t ((i:ℝ) / M) ht0 hq0
    have : ‖f (φ n) t - f (φ m) t‖ ≤ ‖f (φ n) t - f (φ n) ((i:ℝ) / M)‖ +
        ‖f (φ n) ((i:ℝ) / M) - G ((i:ℚ) / M)‖ + ‖f (φ m) ((i:ℝ) / M) - G ((i:ℚ) / M)‖ +
        ‖f (φ m) t - f (φ m) ((i:ℝ) / M)‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (f (φ n) t) (f (φ n) ((i:ℝ) / M)) (f (φ m) t)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f (φ n) ((i:ℝ) / M)) (G ((i:ℚ) / M))
        (f (φ m) t)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (G ((i:ℚ) / M)) (f (φ m) ((i:ℝ) / M))
        (f (φ m) t)
      have r1 : ‖G ((i:ℚ) / M) - f (φ m) ((i:ℝ) / M)‖ = ‖f (φ m) ((i:ℝ) / M) - G ((i:ℚ) / M)‖ :=
        norm_sub_rev _ _
      have r2 : ‖f (φ m) ((i:ℝ) / M) - f (φ m) t‖ = ‖f (φ m) t - f (φ m) ((i:ℝ) / M)‖ :=
        norm_sub_rev _ _
      linarith
    linarith
  have hCauchy : ∀ t, 0 ≤ t → CauchySeq (fun n => f (φ n) t) := by
    intro t ht
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hUC t ht ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN n hn N le_rfl t ⟨ht, le_rfl⟩⟩
  let g : ℝ → E := fun t => limUnder atTop (fun n => f (φ n) t)
  have hg : ∀ t, 0 ≤ t → Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) :=
    fun t ht => (hCauchy t ht).tendsto_limUnder
  refine ⟨φ, hφ, g, ?_, ?_⟩
  · intro t s ht hs
    have := ((hg t ht).sub (hg s hs)).norm
    exact le_of_tendsto' this (fun n => hL (φ n) t s ht hs)
  · intro R hR ε hε
    obtain ⟨N, hN⟩ := hUC R hR (ε / 2) (by linarith)
    rw [eventually_atTop]
    refine ⟨N, fun n hn t ht => ?_⟩
    have hlim := ((tendsto_const_nhds (x := f (φ n) t)).sub (hg t ht.1)).norm
    have : ‖f (φ n) t - g t‖ ≤ ε / 2 := by
      refine le_of_tendsto hlim ?_
      rw [eventually_atTop]
      exact ⟨N, fun m hm => (hN n hn m hm t ht).le⟩
    linarith

end BQ3_P12

namespace BQ3_P12

open Filter Set Topology
open scoped NNReal

theorem aa_nn {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (B : ℝ)
    (f : ℕ → ℝ≥0 → E)
    (hL : ∀ n (t s : ℝ≥0), ‖f n t - f n s‖ ≤ |(t:ℝ) - s|)
    (h0 : ∀ n, ‖f n 0‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ≥0 → E,
      (∀ t s : ℝ≥0, ‖g t - g s‖ ≤ |(t:ℝ) - s|) ∧
      ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ R, ‖f (φ n) t - g t‖ < ε := by
  obtain ⟨φ, hφ, g, hg, hconv⟩ := aa_lemma B (fun n (t : ℝ) => f n t.toNNReal)
    (fun n t s ht hs => by
      have := hL n t.toNNReal s.toNNReal
      rwa [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hs] at this)
    (fun n => by simpa using h0 n)
  refine ⟨φ, hφ, fun t => g t, fun t s => hg t s t.2 s.2, fun R ε hε => ?_⟩
  filter_upwards [hconv R R.2 ε hε] with n hn t ht
  have := hn t ⟨t.2, by exact_mod_cast ht⟩
  simpa using this

def UC (f : ℕ → ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ) : Prop :=
  ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ R, |f n t - g t| < ε

def UCl (f g : ℕ → ℝ≥0 → ℝ) : Prop :=
  ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ R, |f n t - g n t| < ε

theorem UC.add {f₁ f₂ : ℕ → ℝ≥0 → ℝ} {g₁ g₂ : ℝ≥0 → ℝ} (h₁ : UC f₁ g₁) (h₂ : UC f₂ g₂) :
    UC (fun n t => f₁ n t + f₂ n t) (fun t => g₁ t + g₂ t) := by
  intro R ε hε
  filter_upwards [h₁ R (ε/2) (by linarith), h₂ R (ε/2) (by linarith)] with n h1 h2 t ht
  have a := h1 t ht; have b := h2 t ht
  rw [abs_lt] at a b ⊢; constructor <;> linarith

theorem UC.sub {f₁ f₂ : ℕ → ℝ≥0 → ℝ} {g₁ g₂ : ℝ≥0 → ℝ} (h₁ : UC f₁ g₁) (h₂ : UC f₂ g₂) :
    UC (fun n t => f₁ n t - f₂ n t) (fun t => g₁ t - g₂ t) := by
  intro R ε hε
  filter_upwards [h₁ R (ε/2) (by linarith), h₂ R (ε/2) (by linarith)] with n h1 h2 t ht
  have a := h1 t ht; have b := h2 t ht
  rw [abs_lt] at a b ⊢; constructor <;> linarith

theorem UC.const_mul {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (c : ℝ) (h : UC f g) :
    UC (fun n t => c * f n t) (fun t => c * g t) := by
  intro R ε hε
  filter_upwards [h R (ε / (|c| + 1)) (by positivity)] with n h1 t ht
  have a := h1 t ht
  rw [← mul_sub, abs_mul]
  have hc : 0 ≤ |c| := abs_nonneg c
  calc |c| * |f n t - g t| ≤ |c| * (ε / (|c| + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

theorem UC.of_eq {g : ℝ≥0 → ℝ} : UC (fun _ t => g t) g := by
  intro R ε hε
  exact Eventually.of_forall fun n t _ => by simpa using hε

theorem UC.congr {f f' : ℕ → ℝ≥0 → ℝ} {g g' : ℝ≥0 → ℝ} (h : UC f g)
    (hf : ∀ n t, f n t = f' n t) (hg : ∀ t, g t = g' t) : UC f' g' := by
  intro R ε hε
  filter_upwards [h R ε hε] with n h1 t ht
  rw [← hf n t, ← hg t]; exact h1 t ht

theorem UC.of_UCl {f f' : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : UC f' g) (h' : UCl f f') : UC f g := by
  intro R ε hε
  filter_upwards [h R (ε/2) (by linarith), h' R (ε/2) (by linarith)] with n h1 h2 t ht
  have a := h1 t ht; have b := h2 t ht
  rw [abs_lt] at a b ⊢; constructor <;> linarith

theorem UC.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0 → ℝ} {g : ι → ℝ≥0 → ℝ}
    (h : ∀ i ∈ s, UC (f i) (g i)) :
    UC (fun n t => ∑ i ∈ s, f i n t) (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (UC.of_eq (g := fun _ => (0:ℝ)))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have := h1.add h2
    refine this.congr ?_ ?_
    · intro n t; rw [Finset.sum_insert ha]
    · intro t; rw [Finset.sum_insert ha]

theorem UC.tendsto {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : UC f g) (t : ℝ≥0) :
    Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h t ε hε)
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact hN n hn t le_rfl⟩

theorem UC.unique {f : ℕ → ℝ≥0 → ℝ} {g g' : ℝ≥0 → ℝ} (h : UC f g) (h' : UC f g') (t : ℝ≥0) :
    g t = g' t :=
  tendsto_nhds_unique (h.tendsto t) (h'.tendsto t)

theorem UC.nonneg {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : UC f g) (hf : ∀ n t, 0 ≤ f n t)
    (t : ℝ≥0) : 0 ≤ g t :=
  ge_of_tendsto' (h.tendsto t) (fun n => hf n t)

theorem UC.mono {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : UC f g)
    (hf : ∀ n s t, s ≤ t → f n s ≤ f n t) : Monotone g := by
  intro s t hst
  exact le_of_tendsto_of_tendsto' (h.tendsto s) (h.tendsto t) (fun n => hf n s t hst)

theorem UC.of_tendsto {c : ℕ → ℝ} {z : ℝ} (h : Tendsto c atTop (𝓝 z)) :
    UC (fun n _ => c n) (fun _ => z) := by
  intro R ε hε
  have := (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (gt_mem_nhds hε)
  filter_upwards [this] with n hn t _
  simpa [Real.norm_eq_abs] using hn

theorem UC.comp {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : UC f g) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    UC (fun n t => f (φ n) t) g := by
  intro R ε hε
  exact hφ.tendsto_atTop.eventually (h R ε hε)

theorem UCl.congr_right {f g g' : ℕ → ℝ≥0 → ℝ} (h : UCl f g)
    (hg : ∀ n t, g n t = g' n t) : UCl f g' := by
  intro R ε hε
  filter_upwards [h R ε hε] with n h1 t ht
  rw [← hg n t]; exact h1 t ht

theorem lin_bound {s : ℕ → ℝ} {μ : ℝ} (h : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 μ)) :
    ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |s n - μ * n| ≤ ε * n + C := by
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, |s n / n - μ| < ε := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (gt_mem_nhds hε)
    simpa [Real.norm_eq_abs] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨∑ i ∈ Finset.range (N + 1), |s i - μ * i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := Finset.single_le_sum (f := fun i => |s i - μ * i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    have : 0 ≤ ε * n := by positivity
    linarith
  · push Not at hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le N) hn)
    have h1 := hN n hn.le
    have : s n - μ * n = n * (s n / n - μ) := by field_simp
    rw [this, abs_mul, abs_of_pos hnpos]
    have : (0:ℝ) ≤ ∑ i ∈ Finset.range (N + 1), |s i - μ * i| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith

theorem inv1 {m ε C T : ℝ} (hm : 0 < m) (hε : 0 < ε) (hεm : ε ≤ m / 2) (F : ℕ → ℝ)
    (hF : ∀ N : ℕ, |F N - m * N| ≤ ε * N + C) (D : ℕ) (h1 : F D ≤ T) (h2 : T < F (D + 1)) :
    |m * D - T| ≤ ε * D + ε + C + m ∧ m * D ≤ 2 * (T + C) := by
  have a := hF D
  have b := hF (D + 1)
  push_cast at b
  rw [abs_le] at a b
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · nlinarith

theorem tendsto_div_atTop_const {a : ℕ → ℝ} (hat : Tendsto a atTop atTop) (α : ℝ) :
    Tendsto (fun n => α / a n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hat

theorem inv_asymp {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hat : Tendsto a atTop atTop) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto (fun n => c n / a n) atTop (𝓝 0)) (F : ℕ → ℕ → ℝ)
    (hF : ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ n N, |F n N - m * N| ≤ ε * N + C + c n)
    (D : ℕ → ℝ≥0 → ℕ) (T : ℕ → ℝ≥0 → ℝ)
    (hDT : ∀ n t, F n (D n t) ≤ T n t ∧ T n t < F n (D n t + 1) ∧ 0 ≤ T n t ∧
      T n t ≤ a n * (t:ℝ)) :
    UCl (fun n t => (D n t : ℝ) / a n) (fun n t => T n t / (m * a n)) := by
  intro R η hη
  have hR : (0:ℝ) ≤ R := R.2
  set ε := min (m / 2) (η * m ^ 2 / (4 * ((R:ℝ) + 1))) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεm : ε ≤ m / 2 := min_le_left _ _
  have hεη : ε ≤ η * m ^ 2 / (4 * ((R:ℝ) + 1)) := min_le_right _ _
  obtain ⟨C, hC0, hC⟩ := hF ε hε

  have hQ : Tendsto (fun n => ((2 * ε * C / m + ε + C + m) / m) / a n +
      ((2 * ε / m + 1) / m) * (c n / a n)) atTop (𝓝 0) := by
    have := (tendsto_div_atTop_const hat ((2 * ε * C / m + ε + C + m) / m)).add
      (hc.const_mul ((2 * ε / m + 1) / m))
    simpa using this
  filter_upwards [hQ.eventually (gt_mem_nhds (by linarith : (0:ℝ) < η / 2))] with n hn t ht
  obtain ⟨h1, h2, h3, h4⟩ := hDT n t
  have ht2 : (t:ℝ) ≤ R := NNReal.coe_le_coe.2 ht
  have han := ha n
  have hF' : ∀ N : ℕ, |F n N - m * N| ≤ ε * N + (C + c n) := fun N => by
    have := hC n N; linarith
  obtain ⟨i1, i2⟩ := inv1 hm hε hεm (F n) hF' (D n t) h1 h2
  have hTR : T n t ≤ a n * R := le_trans h4 (mul_le_mul_of_nonneg_left ht2 han.le)
  set d : ℝ := (D n t : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have key : |m * d - T n t| ≤ 2 * ε * (a n * R) / m +
      (2 * ε * (C + c n) / m + ε + C + c n + m) := by
    have : ε * d ≤ 2 * ε * (a n * R + C + c n) / m := by
      rw [le_div_iff₀ hm]
      nlinarith
    have e : 2 * ε * (a n * R + C + c n) / m = 2 * ε * (a n * R) / m + 2 * ε * (C + c n) / m := by
      ring
    linarith
  have expr : d / a n - T n t / (m * a n) = (m * d - T n t) / (m * a n) := by
    field_simp
  rw [expr, abs_div, abs_of_pos (by positivity : 0 < m * a n), div_lt_iff₀ (by positivity)]
  have hR1 : 2 * ε * R / m ^ 2 < η / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : ε * (4 * (R + 1)) ≤ η * m ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hεη; linarith
    nlinarith
  have hn' : (2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n) < η / 2 := by
    have e : (2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n) =
        ((2 * ε * C / m + ε + C + m) / m) / a n + ((2 * ε / m + 1) / m) * (c n / a n) := by
      field_simp; ring
    rw [e]; exact hn
  have e1 : 2 * ε * (a n * R) / m = (2 * ε * R / m ^ 2) * (m * a n) := by
    field_simp
  have e2 : (2 * ε * (C + c n) / m + ε + C + c n + m) =
      ((2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n)) * (m * a n) := by
    field_simp
  have hma : 0 < m * a n := by positivity
  calc |m * d - T n t| ≤ _ := key
    _ = (2 * ε * R / m ^ 2) * (m * a n) +
        ((2 * ε * (C + c n) / m + ε + C + c n + m) / (m * a n)) * (m * a n) := by
        rw [← e1, ← e2]
    _ < (η / 2) * (m * a n) + (η / 2) * (m * a n) := by
        gcongr
    _ = η * (m * a n) := by ring

theorem lin_scaled {m : ℝ} (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hat : Tendsto a atTop atTop) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto (fun n => c n / a n) atTop (𝓝 0)) (F : ℕ → ℕ → ℝ)
    (hF : ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ n N, |F n N - m * N| ≤ ε * N + C + c n)
    (Nf : ℕ → ℝ≥0 → ℕ)
    (hN : ∀ R : ℝ≥0, ∃ M, ∀ᶠ n in atTop, ∀ t ≤ R, (Nf n t : ℝ) ≤ M * a n) :
    UCl (fun n t => F n (Nf n t) / a n) (fun n t => m * Nf n t / a n) := by
  intro R η hη
  obtain ⟨M, hM⟩ := hN R
  set ε := η / (2 * (|M| + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC0, hC⟩ := hF ε hε
  have hQ : Tendsto (fun n => C / a n + c n / a n) atTop (𝓝 0) := by
    simpa using (tendsto_div_atTop_const hat C).add hc
  filter_upwards [hM, hQ.eventually (gt_mem_nhds (by linarith : (0:ℝ) < η / 2))]
    with n hMn hn t ht
  have han := ha n
  have h1 := hC n (Nf n t)
  have h2 := hMn t ht
  have e : F n (Nf n t) / a n - m * Nf n t / a n = (F n (Nf n t) - m * Nf n t) / a n := by ring
  rw [e, abs_div, abs_of_pos han, div_lt_iff₀ han]
  have hMa : (Nf n t : ℝ) ≤ |M| * a n := le_trans h2 (by gcongr; exact le_abs_self M)
  have h3 : ε * (Nf n t : ℝ) ≤ ε * (|M| * a n) := by gcongr
  have h4 : ε * (|M| * a n) < η / 2 * a n := by
    rw [hεdef]
    have : η / (2 * (|M| + 1)) * (|M| * a n) = (η / 2) * a n * (|M| / (|M| + 1)) := by
      field_simp
    rw [this]
    have : |M| / (|M| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hpos : 0 < η / 2 * a n := by positivity
    nlinarith
  have h5 : C + c n < η / 2 * a n := by
    have : C / a n + c n / a n = (C + c n) / a n := by ring
    rw [this, div_lt_iff₀ han] at hn; linarith
  linarith

end BQ3_P12

namespace BQ3_P12
open BramsonQueueing.Fluid
open Filter Set Topology MeasureTheory
open scoped NNReal BigOperators

section Net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (N : HLNetwork d S Ω)

theorem T_lip (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (s t : ℝ≥0) (hst : s ≤ t)
    (k : Fin K) :
    0 ≤ (N.path x ω).T t k - (N.path x ω).T s k ∧
    (N.path x ω).T t k - (N.path x ω).T s k ≤ (t:ℝ) - s := by
  have hreg := N.regular x ω hω
  have hT : ∀ l, (N.path x ω).T s l ≤ (N.path x ω).T t l := fun l => (hreg.2.2.1 l).2.2 hst
  have hY : (N.path x ω).Y s (d.station k) ≤ (N.path x ω).Y t (d.station k) := hreg.2.2.2 _ hst
  have e1 := N.station_effort x ω hω s (d.station k)
  have e2 := N.station_effort x ω hω t (d.station k)
  have hk : k ∈ Finset.univ.filter (fun l => d.station l = d.station k) := by simp
  have hsum : (N.path x ω).T t k - (N.path x ω).T s k ≤
      ∑ l ∈ Finset.univ.filter (fun l => d.station l = d.station k),
        ((N.path x ω).T t l - (N.path x ω).T s l) :=
    Finset.single_le_sum (f := fun l => (N.path x ω).T t l - (N.path x ω).T s l)
      (fun l _ => sub_nonneg.2 (hT l)) hk
  rw [Finset.sum_sub_distrib] at hsum
  exact ⟨sub_nonneg.2 (hT k), by linarith⟩

theorem T_zero (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (k : Fin K) :
    (N.path x ω).T 0 k = 0 := by
  rw [(N.cumulative_zero x ω hω).2.2.1]; rfl

theorem T_le (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (k : Fin K) :
    0 ≤ (N.path x ω).T t k ∧ (N.path x ω).T t k ≤ t := by
  have := T_lip N x ω hω 0 t (by simp) k
  rw [T_zero N x ω hω] at this
  simpa using this

noncomputable def sw (x : S) (ω : Ω) (k : Fin K) (m : ℕ) : ℝ :=
  (serviceWork (N.primitives.gamma k) (queueCount (N.states.coordinates x).1 k)
    ((N.states.coordinates x).1.v k) m ω : ℝ)

theorem rs_succ {μ : Measure Ω} (r : PositiveIID Ω μ) (m : ℕ) (ω : Ω) :
    ((renewalSum r (m+1) ω : ℝ≥0) : ℝ) = (renewalSum r m ω : ℝ) + (r.beta m ω : ℝ) := by
  unfold renewalSum; rw [Finset.sum_range_succ]; push_cast; ring

theorem sw_succ (x : S) (ω : Ω) (k : Fin K) (m : ℕ) : sw N x ω k m < sw N x ω k (m + 1) := by
  have hpos : ∀ i, (0:ℝ) < (N.primitives.gamma k).beta i ω := fun i =>
    NNReal.coe_pos.2 (N.primitives.gamma_positive k i ω)
  have hv : 0 < queueCount (N.states.coordinates x).1 k → 0 < (N.states.coordinates x).1.v k :=
    ((N.states.coordinates x).2.2.2.1 k).2.1
  unfold sw serviceWork
  by_cases hz : queueCount (N.states.coordinates x).1 k = 0
  · simp only [hz, if_true]; rw [rs_succ]; linarith [hpos m]
  · simp only [hz, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp only [if_true, renewalSum, Finset.range_zero, Finset.sum_empty, add_zero]
      have := hv (Nat.pos_of_ne_zero hz)
      push_cast; exact_mod_cast this
    · rw [if_neg (Nat.pos_iff_ne_zero.1 hm)]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      push_cast; rw [rs_succ]; linarith [hpos m']

theorem sw_mono (x : S) (ω : Ω) (k : Fin K) : Monotone (sw N x ω k) :=
  monotone_nat_of_le_succ (fun m => (sw_succ N x ω k m).le)

theorem D_bracket (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (k : Fin K) :
    sw N x ω k (N.departures x ω t k) ≤ (N.path x ω).T t k ∧
    (N.path x ω).T t k < sw N x ω k (N.departures x ω t k + 1) := by
  refine ⟨N.cumulative_service x ω hω t k, ?_⟩
  have h := N.residual_service x ω hω t k
  dsimp only at h
  split_ifs at h with hz
  · unfold sw; rw [h]; exact sw_succ N x ω k _
  · have hv : 0 < (N.states.coordinates (N.process.X x t ω)).1.v k :=
      ((N.states.coordinates (N.process.X x t ω)).2.2.2.1 k).2.1 (Nat.pos_of_ne_zero hz)
    have hv' : (0:ℝ) < ((N.states.coordinates (N.process.X x t ω)).1.v k : ℝ) :=
      NNReal.coe_pos.2 hv
    unfold sw; linarith

theorem sw_lin (ω : Ω) (hω : PrimitiveGood N.primitives ω) (k : Fin K) :
    ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ (x : S) (m : ℕ),
      |sw N x ω k m - d.meanService k * m| ≤ ε * m + C + ((N.states.coordinates x).1.v k : ℝ) := by
  intro ε hε
  have hm := d.meanService_pos k
  have h : Tendsto (fun n : ℕ => (renewalSum (N.primitives.gamma k) n ω : ℝ) / n) atTop
      (𝓝 (d.meanService k)) := by
    have := hω.2.1 k; unfold RenewalGood at this; rwa [N.primitives.gamma_mean k] at this
  obtain ⟨C, hC0, hC⟩ := lin_bound h ε hε
  refine ⟨C + d.meanService k, by linarith, fun x m => ?_⟩
  have hv : (0:ℝ) ≤ ((N.states.coordinates x).1.v k : ℝ) := NNReal.coe_nonneg _
  have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold sw serviceWork
  by_cases h0 : queueCount (N.states.coordinates x).1 k = 0
  · simp only [h0, if_true]; have := hC m; nlinarith
  · simp only [h0, if_false]
    rcases Nat.eq_zero_or_pos m with hn0 | hn0
    · subst hn0; simp; nlinarith
    · rw [if_neg (Nat.pos_iff_ne_zero.1 hn0)]
      have h1 := hC (m - 1)
      have e : ((m - 1 : ℕ) : ℝ) = m - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [e] at h1
      push_cast
      have h2 := abs_add_three ((N.states.coordinates x).1.v k : ℝ)
        ((renewalSum (N.primitives.gamma k) (m - 1) ω : ℝ) - d.meanService k * (m - 1))
        (-d.meanService k)
      rw [abs_neg, abs_of_pos hm, abs_of_nonneg hv] at h2
      have : ((N.states.coordinates x).1.v k : ℝ) + (renewalSum (N.primitives.gamma k) (m - 1) ω : ℝ)
          - d.meanService k * m =
          ((N.states.coordinates x).1.v k : ℝ) + ((renewalSum (N.primitives.gamma k) (m - 1) ω : ℝ)
            - d.meanService k * (m - 1)) + -d.meanService k := by ring
      rw [this]
      nlinarith

noncomputable def ep (x : S) (ω : Ω) (k : {k : Fin K // k ∈ d.external}) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ((N.states.coordinates x).1.u k : ℝ) +
    (renewalSum (N.primitives.xi k) (m - 1) ω : ℝ)

theorem xi_good (ω : Ω) (hω : PrimitiveGood N.primitives ω) (k : {k : Fin K // k ∈ d.external}) :
    Tendsto (fun n : ℕ => (renewalSum (N.primitives.xi k) n ω : ℝ) / n) atTop
      (𝓝 (1 / d.alpha k)) := by
  have := hω.1 k; unfold RenewalGood at this; rwa [N.primitives.xi_mean k] at this

theorem ep_lin (ω : Ω) (hω : PrimitiveGood N.primitives ω) (k : {k : Fin K // k ∈ d.external}) :
    ∀ ε, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ (x : S) (m : ℕ),
      |ep N x ω k m - (1 / d.alpha k) * m| ≤ ε * m + C + ((N.states.coordinates x).1.u k : ℝ) := by
  intro ε hε
  have hμ : 0 < 1 / d.alpha k := by have := d.alpha_pos k k.2; positivity
  obtain ⟨C, hC0, hC⟩ := lin_bound (xi_good N ω hω k) ε hε
  refine ⟨C + 1 / d.alpha k, by linarith, fun x m => ?_⟩
  unfold ep
  have hv : (0:ℝ) ≤ ((N.states.coordinates x).1.u k : ℝ) := NNReal.coe_nonneg _
  have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rcases Nat.eq_zero_or_pos m with hn0 | hn0
  · subst hn0; simp only [if_true, Nat.cast_zero, mul_zero, sub_zero, abs_zero, add_zero, zero_add]
    linarith
  · rw [if_neg (Nat.pos_iff_ne_zero.1 hn0)]
    have h1 := hC (m - 1)
    have e : ((m - 1 : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e] at h1
    have h2 := abs_add_three ((N.states.coordinates x).1.u k : ℝ)
      ((renewalSum (N.primitives.xi k) (m - 1) ω : ℝ) - 1 / d.alpha k * (m - 1)) (-(1 / d.alpha k))
    rw [abs_neg, abs_of_pos hμ, abs_of_nonneg hv] at h2
    have : ((N.states.coordinates x).1.u k : ℝ) + (renewalSum (N.primitives.xi k) (m - 1) ω : ℝ)
        - 1 / d.alpha k * m =
        ((N.states.coordinates x).1.u k : ℝ) + ((renewalSum (N.primitives.xi k) (m - 1) ω : ℝ)
          - 1 / d.alpha k * (m - 1)) + -(1 / d.alpha k) := by ring
    rw [this]
    nlinarith

theorem ext_bracket (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω)
    (k : {k : Fin K // k ∈ d.external}) (t : ℝ≥0) :
    ep N x ω k (externalCount (N.primitives.xi k) ((N.states.coordinates x).1.u k) t ω) ≤ t ∧
    (t:ℝ) < ep N x ω k
      (externalCount (N.primitives.xi k) ((N.states.coordinates x).1.u k) t ω + 1) := by
  set u := (N.states.coordinates x).1.u k
  set r := N.primitives.xi k
  set s : Set ℕ := {n : ℕ | n = 0 ∨ u + renewalSum r (n - 1) ω ≤ t} with hs
  have hμ : 0 < 1 / d.alpha k := by have := d.alpha_pos k k.2; positivity
  obtain ⟨C, hC0, hC⟩ := lin_bound (xi_good N ω hω k) (1 / d.alpha k / 2) (by linarith)
  have hbdd : BddAbove s := by
    refine ⟨⌈2 * ((t:ℝ) + C) / (1 / d.alpha k)⌉₊ + 1, fun m hm => ?_⟩
    rcases hm with hm | hm
    · omega
    · by_contra hlt
      push Not at hlt
      have h1 := hC (m - 1)
      have hle : ((renewalSum r (m - 1) ω : ℝ≥0) : ℝ) ≤ t := by
        have : (renewalSum r (m - 1) ω : ℝ≥0) ≤ t := le_trans (le_add_self) hm
        exact_mod_cast this
      have hc := Nat.le_ceil (2 * ((t:ℝ) + C) / (1 / d.alpha k))
      have hm1 : ((⌈2 * ((t:ℝ) + C) / (1 / d.alpha k)⌉₊ : ℕ) : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌈2 * ((t:ℝ) + C) / (1 / d.alpha k)⌉₊ < m - 1)
      have h3 : 2 * ((t:ℝ) + C) < (1 / d.alpha k) * ((m - 1 : ℕ) : ℝ) := by
        have := lt_of_le_of_lt hc hm1
        rw [div_lt_iff₀ hμ] at this; linarith
      rw [abs_le] at h1
      have : (0:ℝ) ≤ t := t.2
      nlinarith
  have hne : s.Nonempty := ⟨0, Or.inl rfl⟩
  have hmem : sSup s ∈ s := Nat.sSup_mem hne hbdd
  have hnot : sSup s + 1 ∉ s := fun h => by
    have := le_csSup hbdd h; omega
  have he : externalCount r u t ω = sSup s := rfl
  rw [he]
  constructor
  · unfold ep
    split_ifs with h0
    · exact t.2
    · rcases hmem with h | h
      · exact absurd h h0
      · exact_mod_cast h
  · unfold ep
    rw [if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    have : ¬ (u + renewalSum r (sSup s) ω ≤ t) := fun h =>
      hnot (Or.inr (by simpa using h))
    push Not at this
    exact_mod_cast this

noncomputable def extA (x : S) (ω : Ω) (t : ℝ≥0) (k : Fin K) : ℕ :=
  if h : k ∈ d.external then
    externalCount (N.primitives.xi ⟨k, h⟩) ((N.states.coordinates x).1.u k) t ω else 0

theorem arrivals_eq (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (k : Fin K) :
    N.arrivals x ω t k = extA N x ω t k +
      ∑ l, routingCount N.primitives l k (N.departures x ω t l) ω :=
  N.routing x ω hω t k

theorem routing_le {μ : Measure Ω} (p : PrimitiveTriple d Ω μ) (l k : Fin K) (m : ℕ) (ω : Ω) :
    routingCount p l k m ω ≤ m := by
  unfold routingCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem pA (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (k : Fin K) :
    (N.path x ω).A t k = N.arrivals x ω t k := (N.count_identification x ω hω t k).1

theorem pD (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (k : Fin K) :
    (N.path x ω).D t k = N.departures x ω t k := (N.count_identification x ω hω t k).2.1

theorem pZ0 (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (k : Fin K) :
    (N.path x ω).Z 0 k = queueCount (N.states.coordinates x).1 k := by
  rw [(N.count_identification x ω hω 0 k).2.2, N.initial x ω hω]

theorem pZ (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (k : Fin K) :
    (N.path x ω).Z t k = queueCount (N.states.coordinates x).1 k + N.arrivals x ω t k -
      N.departures x ω t k := by
  rw [N.flow x ω hω t k, pZ0 N x ω hω, pA N x ω hω, pD N x ω hω]

theorem pW (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (j : Fin J) :
    (N.path x ω).W t j = ∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
      (sw N x ω k (queueCount (N.states.coordinates x).1 k + N.arrivals x ω t k) -
        (N.path x ω).T t k) := by
  rw [N.workload x ω hω t j, Finset.sum_sub_distrib]; rfl

theorem pY (x : S) (ω : Ω) (hω : PrimitiveGood N.primitives ω) (t : ℝ≥0) (j : Fin J) :
    (N.path x ω).Y t j = t - ∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
      (N.path x ω).T t k := by
  have := N.station_effort x ω hω t j; linarith

end Net

end BQ3_P12

namespace BQ3_P12
open BramsonQueueing.Fluid
open Filter Set Topology MeasureTheory
open scoped NNReal BigOperators

section Sc
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (N : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood N.primitives ω)
    (a : ℕ → ℝ≥0) (x : ℕ → S) (hadm : AdmissibleScaling N a x)

include hadm in
theorem ha_pos (i : ℕ) : (0:ℝ) < a i := NNReal.coe_pos.2 (hadm.1 i)

include hadm in
theorem ha_top : Tendsto (fun i => (a i : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hadm.2.1

include hadm in
theorem c_v (k : Fin K) :
    Tendsto (fun i => ((N.states.coordinates (x i)).1.v k : ℝ) / a i) atTop (𝓝 0) := by
  have h := hadm.2.2.2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => div_nonneg (NNReal.coe_nonneg _) (ha_pos N a x hadm i).le) (fun i => ?_)
  refine div_le_div_of_nonneg_right ?_ (ha_pos N a x hadm i).le
  unfold HLNetwork.vMass; push_cast
  exact Finset.single_le_sum (f := fun k => ((N.states.coordinates (x i)).1.v k : ℝ))
    (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ k)

include hadm in
theorem c_u (k : Fin K) :
    Tendsto (fun i => ((N.states.coordinates (x i)).1.u k : ℝ) / a i) atTop (𝓝 0) := by
  have h := hadm.2.2.2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => div_nonneg (NNReal.coe_nonneg _) (ha_pos N a x hadm i).le) (fun i => ?_)
  refine div_le_div_of_nonneg_right ?_ (ha_pos N a x hadm i).le
  unfold HLNetwork.uMass; push_cast
  exact Finset.single_le_sum (f := fun k => ((N.states.coordinates (x i)).1.u k : ℝ))
    (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ k)

include hω hadm in
theorem est_D (k : Fin K) :
    UCl (fun i t => (N.departures (x i) ω (a i * t) k : ℝ) / a i)
      (fun i t => (N.path (x i) ω).T (a i * t) k / (d.meanService k * a i)) := by
  refine inv_asymp (d.meanService_pos k) (fun i => (a i : ℝ)) (ha_pos N a x hadm) (ha_top N a x hadm)
    (fun i => ((N.states.coordinates (x i)).1.v k : ℝ)) (fun i => NNReal.coe_nonneg _)
    (c_v N a x hadm k) (fun i M => sw N (x i) ω k M) ?_
    (fun i t => N.departures (x i) ω (a i * t) k)
    (fun i t => (N.path (x i) ω).T (a i * t) k) ?_
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := sw_lin N ω hω k ε hε
    exact ⟨C, hC0, fun i M => hC _ M⟩
  · intro i t
    have hb := D_bracket N (x i) ω hω (a i * t) k
    have hl := T_le N (x i) ω hω (a i * t) k
    push_cast at hl
    exact ⟨hb.1, hb.2, hl.1, hl.2⟩

include hω hadm in
theorem bD (k : Fin K) : ∀ R : ℝ≥0, ∃ M, ∀ᶠ i in atTop, ∀ t ≤ R,
    (N.departures (x i) ω (a i * t) k : ℝ) ≤ M * a i := by
  intro R
  refine ⟨R / d.meanService k + 1, ?_⟩
  filter_upwards [est_D N ω hω a x hadm k R 1 one_pos] with i hn t ht
  have h1 := hn t ht
  have han := ha_pos N a x hadm i
  have hm := d.meanService_pos k
  have hl := T_le N (x i) ω hω (a i * t) k
  push_cast at hl
  have htR : (t:ℝ) ≤ R := NNReal.coe_le_coe.2 ht
  have h2 : (N.path (x i) ω).T (a i * t) k / (d.meanService k * a i) ≤ R / d.meanService k := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have : (N.path (x i) ω).T (a i * t) k ≤ a i * R := by nlinarith
    nlinarith
  rw [abs_lt] at h1
  have h3 : (N.departures (x i) ω (a i * t) k : ℝ) / a i ≤ R / d.meanService k + 1 := by
    linarith
  rwa [div_le_iff₀ han] at h3

include hω hadm in
theorem est_E (k : Fin K) :
    UCl (fun i t => (extA N (x i) ω (a i * t) k : ℝ) / a i)
      (fun _ t => d.alpha k * t) := by
  by_cases hk : k ∈ d.external
  · set kk : {k : Fin K // k ∈ d.external} := ⟨k, hk⟩
    have hl := d.alpha_pos k hk
    have h := inv_asymp (m := 1 / d.alpha k) (by positivity) (fun i => (a i : ℝ))
      (ha_pos N a x hadm) (ha_top N a x hadm)
      (fun i => ((N.states.coordinates (x i)).1.u k : ℝ)) (fun i => NNReal.coe_nonneg _)
      (c_u N a x hadm k) (fun i M => ep N (x i) ω kk M) ?_
      (fun i t => extA N (x i) ω (a i * t) k) (fun i t => (a i : ℝ) * t) ?_
    · intro R ε hε
      filter_upwards [h R ε hε] with i hn t ht
      have := hn t ht
      have han := ha_pos N a x hadm i
      have e : (a i : ℝ) * t / (1 / d.alpha k * a i) = d.alpha k * t := by
        field_simp
      rwa [e] at this
    · intro ε hε
      obtain ⟨C, hC0, hC⟩ := ep_lin N ω hω kk ε hε
      exact ⟨C, hC0, fun i M => hC _ M⟩
    · intro i t
      have hb := ext_bracket N (x i) ω hω kk (a i * t)
      have he : extA N (x i) ω (a i * t) k =
          externalCount (N.primitives.xi kk) ((N.states.coordinates (x i)).1.u kk) (a i * t) ω := by
        unfold extA; rw [dif_pos hk]
      rw [he]
      push_cast at hb
      exact ⟨hb.1, hb.2, by positivity, le_rfl⟩
  · have hl0 : d.alpha k = 0 := d.alpha_zero k hk
    intro R ε hε
    refine Eventually.of_forall (fun i t _ => ?_)
    have : extA N (x i) ω (a i * t) k = 0 := by unfold extA; rw [dif_neg hk]
    simp only [this, hl0]; simpa using hε

include hω hadm in
theorem bE (k : Fin K) : ∀ R : ℝ≥0, ∃ M, ∀ᶠ i in atTop, ∀ t ≤ R,
    (extA N (x i) ω (a i * t) k : ℝ) ≤ M * a i := by
  intro R
  refine ⟨d.alpha k * R + 1, ?_⟩
  filter_upwards [est_E N ω hω a x hadm k R 1 one_pos] with i hn t ht
  have h1 := hn t ht
  have han := ha_pos N a x hadm i
  have hl : 0 ≤ d.alpha k := by
    by_cases hk : k ∈ d.external
    · exact (d.alpha_pos k hk).le
    · rw [d.alpha_zero k hk]
  have htR : (t:ℝ) ≤ R := NNReal.coe_le_coe.2 ht
  rw [abs_lt] at h1
  have h3 : (extA N (x i) ω (a i * t) k : ℝ) / a i ≤ d.alpha k * R + 1 := by
    nlinarith
  rwa [div_le_iff₀ han] at h3

include hω hadm in
theorem est_R (l k : Fin K) :
    UCl (fun i t => (routingCount N.primitives l k (N.departures (x i) ω (a i * t) l) ω : ℝ) / a i)
      (fun i t => d.routing l k * (N.departures (x i) ω (a i * t) l : ℝ) / a i) := by
  refine lin_scaled (fun i => (a i : ℝ)) (ha_pos N a x hadm) (ha_top N a x hadm) (fun _ => 0)
    (fun _ => le_rfl) (by simp)
    (fun _ M => (routingCount N.primitives l k M ω : ℝ)) ?_
    (fun i t => N.departures (x i) ω (a i * t) l) (bD N ω hω a x hadm l)
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := lin_bound (hω.2.2 l k) ε hε
  exact ⟨C, hC0, fun n M => by simpa using hC M⟩

noncomputable def wArg (i : ℕ) (t : ℝ≥0) (k : Fin K) : ℕ :=
  queueCount (N.states.coordinates (x i)).1 k + N.arrivals (x i) ω (a i * t) k

include hω hadm in
theorem bW (k : Fin K) : ∀ R : ℝ≥0, ∃ M, ∀ᶠ i in atTop, ∀ t ≤ R,
    (wArg N ω a x i t k : ℝ) ≤ M * a i := by
  intro R
  obtain ⟨B, hB⟩ := hadm.2.2.1
  obtain ⟨ME, hME⟩ := bE N ω hω a x hadm k R
  choose MD hMD using fun l => bD N ω hω a x hadm l R
  refine ⟨B + ME + ∑ l, MD l, ?_⟩
  have hall : ∀ᶠ i in atTop, ∀ l, ∀ t ≤ R,
      (N.departures (x i) ω (a i * t) l : ℝ) ≤ MD l * a i := eventually_all.2 hMD
  filter_upwards [hME, hall] with i hE hD t ht
  unfold wArg
  rw [arrivals_eq N (x i) ω hω]
  have han := ha_pos N a x hadm i
  have h1 : (queueCount (N.states.coordinates (x i)).1 k : ℝ) ≤ B * a i := by
    have := hB i
    rw [div_le_iff₀ han] at this
    have h' : queueCount (N.states.coordinates (x i)).1 k ≤ (N.states.coordinates (x i)).1.jobs.length :=
      List.length_filter_le _ _
    have : (queueCount (N.states.coordinates (x i)).1 k : ℝ) ≤
        (N.states.coordinates (x i)).1.jobs.length := by exact_mod_cast h'
    unfold HLNetwork.zMass at *
    push_cast at *
    linarith
  have h2 : (∑ l, (routingCount N.primitives l k (N.departures (x i) ω (a i * t) l) ω : ℝ)) ≤
      ∑ l, MD l * a i := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have := routing_le N.primitives l k (N.departures (x i) ω (a i * t) l) ω
    have : (routingCount N.primitives l k (N.departures (x i) ω (a i * t) l) ω : ℝ) ≤
        N.departures (x i) ω (a i * t) l := by exact_mod_cast this
    linarith [hD l t ht]
  rw [← Finset.sum_mul] at h2
  push_cast
  have := hE t ht
  nlinarith

include hω hadm in
theorem est_W (k : Fin K) :
    UCl (fun i t => sw N (x i) ω k (wArg N ω a x i t k) / a i)
      (fun i t => d.meanService k * (wArg N ω a x i t k : ℝ) / a i) := by
  refine lin_scaled (fun i => (a i : ℝ)) (ha_pos N a x hadm) (ha_top N a x hadm)
    (fun i => ((N.states.coordinates (x i)).1.v k : ℝ))
    (fun i => NNReal.coe_nonneg _) (c_v N a x hadm k)
    (fun i M => sw N (x i) ω k M) ?_
    (fun i t => wArg N ω a x i t k) (bW N ω hω a x hadm k)
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := sw_lin N ω hω k ε hε
  exact ⟨C, hC0, fun i M => hC _ M⟩

end Sc

end BQ3_P12

namespace BQ3_P12
open BramsonQueueing.Fluid
open Filter Set Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable def mkL {K J : ℕ} (d : NetworkData K J) (Tb : ℝ≥0 → Fin K → ℝ) (zb : Fin K → ℝ) :
    SixPath K J where
  A := fun t k => d.alpha k * t + ∑ l, d.routing l k * (Tb t l / d.meanService l)
  D := fun t k => Tb t k / d.meanService k
  T := Tb
  W := fun t j => (∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
      d.meanService k * (zb k + (d.alpha k * t + ∑ l, d.routing l k * (Tb t l / d.meanService l)))) -
      ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), Tb t k
  Y := fun t j => t - ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), Tb t k
  Z := fun t k => zb k + (d.alpha k * t + ∑ l, d.routing l k * (Tb t l / d.meanService l)) -
    Tb t k / d.meanService k

theorem sixUOC_of {K J : ℕ} (f : ℕ → SixPath K J) (q : SixPath K J)
    (hA : ∀ k, UC (fun n t => (f n).A t k) (fun t => q.A t k))
    (hD : ∀ k, UC (fun n t => (f n).D t k) (fun t => q.D t k))
    (hT : ∀ k, UC (fun n t => (f n).T t k) (fun t => q.T t k))
    (hZ : ∀ k, UC (fun n t => (f n).Z t k) (fun t => q.Z t k))
    (hW : ∀ j, UC (fun n t => (f n).W t j) (fun t => q.W t j))
    (hY : ∀ j, UC (fun n t => (f n).Y t j) (fun t => q.Y t j)) :
    SixUOC f q := by
  intro R ε hε
  have h1 : ∀ᶠ n in atTop, ∀ k, ∀ t ≤ R,
      |(f n).A t k - q.A t k| < ε ∧ |(f n).D t k - q.D t k| < ε ∧
        |(f n).T t k - q.T t k| < ε ∧ |(f n).Z t k - q.Z t k| < ε := by
    rw [eventually_all]
    intro k
    filter_upwards [hA k R ε hε, hD k R ε hε, hT k R ε hε, hZ k R ε hε]
      with n a1 a2 a3 a4 t ht
    exact ⟨a1 t ht, a2 t ht, a3 t ht, a4 t ht⟩
  have h2 : ∀ᶠ n in atTop, ∀ j, ∀ t ≤ R,
      |(f n).W t j - q.W t j| < ε ∧ |(f n).Y t j - q.Y t j| < ε := by
    rw [eventually_all]
    intro j
    filter_upwards [hW j R ε hε, hY j R ε hε] with n a1 a2 t ht
    exact ⟨a1 t ht, a2 t ht⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h1.and h2)
  exact ⟨n0, fun n hn t ht => ⟨fun k => (hn0 n hn).1 k t ht, fun j => (hn0 n hn).2 j t ht⟩⟩

section Conv
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (N : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood N.primitives ω)
    (a : ℕ → ℝ≥0) (x : ℕ → S) (hadm : AdmissibleScaling N a x)

include hω hadm in
theorem main_conv (Tb : ℝ≥0 → Fin K → ℝ) (zb : Fin K → ℝ)
    (hT : ∀ k, UC (fun i t => (N.path (x i) ω).T (a i * t) k / a i) (fun t => Tb t k))
    (hz : ∀ k, Tendsto (fun i => (queueCount (N.states.coordinates (x i)).1 k : ℝ) / a i) atTop
      (𝓝 (zb k))) :
    (∀ k, UC (fun i t => (N.path (x i) ω).A (a i * t) k / a i) (fun t => (mkL d Tb zb).A t k)) ∧
    (∀ k, UC (fun i t => (N.path (x i) ω).D (a i * t) k / a i) (fun t => (mkL d Tb zb).D t k)) ∧
    (∀ k, UC (fun i t => (N.path (x i) ω).Z (a i * t) k / a i) (fun t => (mkL d Tb zb).Z t k)) ∧
    (∀ j, UC (fun i t => (N.path (x i) ω).W (a i * t) j / a i) (fun t => (mkL d Tb zb).W t j)) ∧
    (∀ j, UC (fun i t => (N.path (x i) ω).Y (a i * t) j / a i) (fun t => (mkL d Tb zb).Y t j)) := by
  have ha := ha_pos N a x hadm
  have hm := d.meanService_pos
  have hDep : ∀ k, UC (fun i t => (N.departures (x i) ω (a i * t) k : ℝ) / a i)
      (fun t => Tb t k / d.meanService k) := by
    intro k
    have h1 := (est_D N ω hω a x hadm k).congr_right (g' := fun i t =>
      1 / d.meanService k * ((N.path (x i) ω).T (a i * t) k / a i))
      (fun i t => by have := ha i; have := hm k; field_simp)
    have h2 := UC.of_UCl ((hT k).const_mul (1 / d.meanService k)) h1
    exact h2.congr (fun i t => rfl) (fun t => by field_simp)
  have hD : ∀ k, UC (fun i t => (N.path (x i) ω).D (a i * t) k / a i)
      (fun t => (mkL d Tb zb).D t k) :=
    fun k => (hDep k).congr (fun i t => by rw [pD N (x i) ω hω]) (fun t => rfl)
  have hE : ∀ k, UC (fun i t => (extA N (x i) ω (a i * t) k : ℝ) / a i)
      (fun t => d.alpha k * t) :=
    fun k => UC.of_UCl (UC.of_eq (g := fun t => d.alpha k * t)) (est_E N ω hω a x hadm k)
  have hR : ∀ l k, UC (fun i t =>
      (routingCount N.primitives l k (N.departures (x i) ω (a i * t) l) ω : ℝ) / a i)
      (fun t => d.routing l k * (Tb t l / d.meanService l)) := by
    intro l k
    have h1 := (est_R N ω hω a x hadm l k).congr_right (g' := fun i t =>
      d.routing l k * ((N.departures (x i) ω (a i * t) l : ℝ) / a i))
      (fun i t => by ring)
    exact UC.of_UCl ((hDep l).const_mul _) h1
  have hA : ∀ k, UC (fun i t => (N.path (x i) ω).A (a i * t) k / a i)
      (fun t => (mkL d Tb zb).A t k) := by
    intro k
    have := (hE k).add (UC.sum Finset.univ (fun l _ => hR l k))
    refine this.congr (fun i t => ?_) (fun t => rfl)
    rw [pA N (x i) ω hω, arrivals_eq N (x i) ω hω]; push_cast; rw [add_div, Finset.sum_div]
  have hZ : ∀ k, UC (fun i t => (N.path (x i) ω).Z (a i * t) k / a i)
      (fun t => (mkL d Tb zb).Z t k) := by
    intro k
    have := ((UC.of_tendsto (hz k)).add (hA k)).sub (hD k)
    refine this.congr (fun i t => ?_) (fun t => rfl)
    rw [pZ N (x i) ω hω, pA N (x i) ω hω, pD N (x i) ω hω]
    push_cast; ring
  have hCS : ∀ k, UC (fun i t => sw N (x i) ω k (wArg N ω a x i t k) / a i)
      (fun t => d.meanService k * (zb k + (mkL d Tb zb).A t k)) := by
    intro k
    have h1 := (est_W N ω hω a x hadm k).congr_right (g' := fun i t =>
      d.meanService k * ((queueCount (N.states.coordinates (x i)).1 k : ℝ) / a i +
        (N.path (x i) ω).A (a i * t) k / a i))
      (fun i t => by unfold wArg; rw [pA N (x i) ω hω]; push_cast; ring)
    exact UC.of_UCl (((UC.of_tendsto (hz k)).add (hA k)).const_mul _) h1
  have hW : ∀ j, UC (fun i t => (N.path (x i) ω).W (a i * t) j / a i)
      (fun t => (mkL d Tb zb).W t j) := by
    intro j
    have := UC.sum (Finset.univ.filter (fun k => d.station k = j))
      (fun k _ => (hCS k).sub (hT k))
    refine this.congr (fun i t => ?_) (fun t => ?_)
    · rw [pW N (x i) ω hω, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      unfold wArg; ring
    · show _ = (∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
        d.meanService k * (zb k + (d.alpha k * t + ∑ l, d.routing l k * (Tb t l / d.meanService l)))) -
        ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), Tb t k
      rw [← Finset.sum_sub_distrib]; rfl
  have hY : ∀ j, UC (fun i t => (N.path (x i) ω).Y (a i * t) j / a i)
      (fun t => (mkL d Tb zb).Y t j) := by
    intro j
    have := (UC.of_eq (g := fun t => (t:ℝ))).sub
      (UC.sum (Finset.univ.filter (fun k => d.station k = j)) (fun k _ => hT k))
    refine this.congr (fun i t => ?_) (fun t => rfl)
    rw [pY N (x i) ω hω, sub_div, Finset.sum_div]
    have := ha i
    congr 1
    push_cast; field_simp
  exact ⟨hA, hD, hZ, hW, hY⟩

end Conv

end BQ3_P12

namespace BQ3_P12
open BramsonQueueing.Fluid
open Filter Set Topology MeasureTheory
open scoped NNReal BigOperators

section SolSec
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (N : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood N.primitives ω)
    (a : ℕ → ℝ≥0) (x : ℕ → S) (hadm : AdmissibleScaling N a x)

include hω hadm in
theorem mkL_sol (Tb : ℝ≥0 → Fin K → ℝ) (zb : Fin K → ℝ)
    (hTl : ∀ k (s t : ℝ≥0), |Tb t k - Tb s k| ≤ |(t:ℝ) - s|)
    (hT : ∀ k, UC (fun i t => (N.path (x i) ω).T (a i * t) k / a i) (fun t => Tb t k))
    (hA : ∀ k, UC (fun i t => (N.path (x i) ω).A (a i * t) k / a i) (fun t => (mkL d Tb zb).A t k))
    (hD : ∀ k, UC (fun i t => (N.path (x i) ω).D (a i * t) k / a i) (fun t => (mkL d Tb zb).D t k))
    (hZ : ∀ k, UC (fun i t => (N.path (x i) ω).Z (a i * t) k / a i) (fun t => (mkL d Tb zb).Z t k))
    (hW : ∀ j, UC (fun i t => (N.path (x i) ω).W (a i * t) j / a i) (fun t => (mkL d Tb zb).W t j))
    (hY : ∀ j, UC (fun i t => (N.path (x i) ω).Y (a i * t) j / a i) (fun t => (mkL d Tb zb).Y t j)) :
    BasicFluid d (mkL d Tb zb) := by
  have ha := ha_pos N a x hadm
  have hm := d.meanService_pos
  have hreg : ∀ i, FluidRegular (N.path (x i) ω) := fun i => N.regular (x i) ω hω
  have T0 : ∀ k, Tb 0 k = 0 := by
    intro k
    have h := (hT k).tendsto 0
    have e : (fun i => (N.path (x i) ω).T (a i * 0) k / (a i : ℝ)) = fun _ => 0 := by
      funext i; rw [mul_zero, T_zero N (x i) ω hω k, zero_div]
    rw [e] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have Ann : ∀ t k, 0 ≤ (mkL d Tb zb).A t k := fun t k =>
    (hA k).nonneg (fun i t => div_nonneg ((hreg i).1 _ k).1 (ha i).le) t
  have Dnn : ∀ t k, 0 ≤ (mkL d Tb zb).D t k := fun t k =>
    (hD k).nonneg (fun i t => div_nonneg ((hreg i).1 _ k).2.1 (ha i).le) t
  have Tnn : ∀ t k, 0 ≤ (mkL d Tb zb).T t k := fun t k =>
    (hT k).nonneg (fun i t => div_nonneg ((hreg i).1 _ k).2.2.1 (ha i).le) t
  have Znn : ∀ t k, 0 ≤ (mkL d Tb zb).Z t k := fun t k =>
    (hZ k).nonneg (fun i t => div_nonneg ((hreg i).1 _ k).2.2.2 (ha i).le) t
  have Wnn : ∀ t j, 0 ≤ (mkL d Tb zb).W t j := fun t j =>
    (hW j).nonneg (fun i t => div_nonneg ((hreg i).2.1 _ j).1 (ha i).le) t
  have Ynn : ∀ t j, 0 ≤ (mkL d Tb zb).Y t j := fun t j =>
    (hY j).nonneg (fun i t => div_nonneg ((hreg i).2.1 _ j).2 (ha i).le) t
  have Amono : ∀ k, Monotone (fun t => (mkL d Tb zb).A t k) := fun k =>
    (hA k).mono (fun i s t hst => div_le_div_of_nonneg_right
      (((hreg i).2.2.1 k).1 (by gcongr)) (ha i).le)
  have Dmono : ∀ k, Monotone (fun t => (mkL d Tb zb).D t k) := fun k =>
    (hD k).mono (fun i s t hst => div_le_div_of_nonneg_right
      (((hreg i).2.2.1 k).2.1 (by gcongr)) (ha i).le)
  have Tmono : ∀ k, Monotone (fun t => (mkL d Tb zb).T t k) := fun k =>
    (hT k).mono (fun i s t hst => div_le_div_of_nonneg_right
      (((hreg i).2.2.1 k).2.2 (by gcongr)) (ha i).le)
  have Ymono : ∀ j, Monotone (fun t => (mkL d Tb zb).Y t j) := fun j =>
    (hY j).mono (fun i s t hst => div_le_div_of_nonneg_right
      (((hreg i).2.2.2 j) (by gcongr)) (ha i).le)
  have Z0 : ∀ k, (mkL d Tb zb).Z 0 k = zb k := by
    intro k; simp [mkL, T0]
  refine ⟨⟨fun t k => ⟨Ann t k, Dnn t k, Tnn t k, Znn t k⟩, fun t j => ⟨Wnn t j, Ynn t j⟩,
    fun k => ⟨Amono k, Dmono k, Tmono k⟩, Ymono⟩, fun t k => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k; rw [Z0]; rfl
  · intro t j; simp only [Z0]; rfl
  · intro t j
    show (∑ k ∈ Finset.univ.filter (fun k => d.station k = j), Tb t k) +
      ((t:ℝ) - ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), Tb t k) = t
    ring
  · 
    intro j s t hst hlt
    by_contra hne
    push Not at hne
    have hpos : ∀ u ∈ Icc s t, 0 < (mkL d Tb zb).W u j := fun u hu =>
      lt_of_le_of_ne (Wnn u j) (Ne.symm (hne u hu))
    have hTc : ∀ k, Continuous (fun u => Tb u k) := fun k =>
      (LipschitzWith.of_dist_le_mul (K := 1) (fun u v => by
        rw [Real.dist_eq, NNReal.dist_eq]; simpa using hTl k v u)).continuous
    have hc : Continuous (fun u => (mkL d Tb zb).W u j) := by
      show Continuous (fun u : ℝ≥0 => (∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
        d.meanService k * (zb k + (d.alpha k * (u:ℝ) +
          ∑ l, d.routing l k * (Tb u l / d.meanService l)))) -
        ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), Tb u k)
      refine (continuous_finset_sum _ (fun k _ => ?_)).sub
        (continuous_finset_sum _ (fun k _ => hTc k))
      exact continuous_const.mul (continuous_const.add ((continuous_const.mul
        NNReal.continuous_coe).add (continuous_finset_sum _
          (fun l _ => continuous_const.mul ((hTc l).div_const _)))))
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst) hc.continuousOn
    have hδ := hpos t0 ht0
    have hε : 0 < min ((mkL d Tb zb).W t0 j / 2)
        (((mkL d Tb zb).Y t j - (mkL d Tb zb).Y s j) / 2) :=
      lt_min (by linarith) (by linarith)
    have hε1 := min_le_left ((mkL d Tb zb).W t0 j / 2)
        (((mkL d Tb zb).Y t j - (mkL d Tb zb).Y s j) / 2)
    have hε2 := min_le_right ((mkL d Tb zb).W t0 j / 2)
        (((mkL d Tb zb).Y t j - (mkL d Tb zb).Y s j) / 2)
    obtain ⟨i, hn1, hn2⟩ := ((hW j t _ hε).and (hY j t _ hε)).exists
    have han := ha i
    have hai : 0 < a i := hadm.1 i
    have hWpos : ∀ u ∈ Icc s t, 0 < (N.path (x i) ω).W (a i * u) j := by
      intro u hu
      have h1 := hn1 u hu.2
      have hmt : (mkL d Tb zb).W t0 j ≤ (mkL d Tb zb).W u j := hmin hu
      dsimp only at h1
      rw [abs_lt] at h1
      have h2 : 0 < (N.path (x i) ω).W (a i * u) j / a i := by linarith
      exact (div_pos_iff_of_pos_right han).1 h2
    have hflat : (N.path (x i) ω).Y (a i * t) j ≤ (N.path (x i) ω).Y (a i * s) j := by
      by_contra hlt'
      push Not at hlt'
      obtain ⟨u', hu', hW0⟩ := N.nonidling (x i) ω hω j (a i * s) (a i * t) (by gcongr) hlt'
      have hu'' : u' / a i ∈ Icc s t :=
        ⟨(le_div_iff₀ hai).2 (by rw [mul_comm]; exact hu'.1),
         (div_le_iff₀ hai).2 (by rw [mul_comm]; exact hu'.2)⟩
      have := hWpos _ hu''
      have e : a i * (u' / a i) = u' := by field_simp
      rw [e] at this
      linarith
    have e1 := hn2 s hst
    have e2 := hn2 t le_rfl
    dsimp only at e1 e2
    rw [abs_lt] at e1 e2
    have : (N.path (x i) ω).Y (a i * t) j / a i ≤ (N.path (x i) ω).Y (a i * s) j / a i :=
      div_le_div_of_nonneg_right hflat han.le
    linarith
  · intro t k
    show Tb t k = d.meanService k * (Tb t k / d.meanService k)
    have := hm k; field_simp

end SolSec

theorem adm_comp {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (N : HLNetwork d S Ω) {a : ℕ → ℝ≥0} {x : ℕ → S} (hadm : AdmissibleScaling N a x)
    {r : ℕ → ℕ} (hr : StrictMono r) : AdmissibleScaling N (a ∘ r) (x ∘ r) := by
  obtain ⟨h1, h2, ⟨B, hB⟩, h4, h5⟩ := hadm
  exact ⟨fun n => h1 (r n), h2.comp hr.tendsto_atTop, ⟨B, fun n => hB (r n)⟩,
    h4.comp hr.tendsto_atTop, h5.comp hr.tendsto_atTop⟩

theorem part1 {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (N : HLNetwork d S Ω) :
    ∀ ω, PrimitiveGood N.primitives ω → ∀ a x, AdmissibleScaling N a x →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ q : SixPath K J,
        SixUOC (fun i => scaleSix (a (r i)) (N.path (x (r i)) ω)) q ∧ BasicFluid d q := by
  intro ω hω a x hadm
  have ha := ha_pos N a x hadm
  let f : ℕ → ℝ≥0 → (Fin K → ℝ) := fun i t k => (N.path (x i) ω).T (a i * t) k / a i
  have hLip : ∀ i (t s : ℝ≥0), ‖f i t - f i s‖ ≤ |(t:ℝ) - s| := by
    intro i t s
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun k => ?_)
    have han := ha i
    simp only [f, Pi.sub_apply, Real.norm_eq_abs]
    rw [← sub_div, abs_div, abs_of_pos han, div_le_iff₀ han]
    rcases le_total s t with hst | hst
    · have hl := T_lip N (x i) ω hω (a i * s) (a i * t) (by gcongr) k
      have hst' : (s:ℝ) ≤ t := NNReal.coe_le_coe.2 hst
      push_cast at hl
      rw [abs_of_nonneg hl.1, abs_of_nonneg (by linarith)]; nlinarith [hl.2]
    · have hl := T_lip N (x i) ω hω (a i * t) (a i * s) (by gcongr) k
      have hst' : (t:ℝ) ≤ s := NNReal.coe_le_coe.2 hst
      push_cast at hl
      rw [abs_sub_comm, abs_sub_comm (t:ℝ), abs_of_nonneg hl.1, abs_of_nonneg (by linarith)]
      nlinarith [hl.2]
  have h0 : ∀ i, ‖f i 0‖ ≤ 0 := by
    intro i
    have : f i 0 = 0 := by funext k; simp [f, T_zero N (x i) ω hω]
    rw [this, norm_zero]
  obtain ⟨φ1, hφ1, g, hgL, hg1⟩ := aa_nn 0 f hLip h0
  obtain ⟨B, hB⟩ := hadm.2.2.1
  have hB0 : 0 ≤ B := le_trans (div_nonneg (Nat.cast_nonneg _) (ha 0).le) (hB 0)
  let z : ℕ → Fin K → ℝ := fun i k =>
    (queueCount (N.states.coordinates (x (φ1 i))).1 k : ℝ) / a (φ1 i)
  have hzmem : ∀ i, z i ∈ Metric.closedBall (0 : Fin K → ℝ) B := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hB0).2 (fun k => ?_)
    have han := ha (φ1 i)
    simp only [z, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) han.le)]
    refine le_trans ?_ (hB (φ1 i))
    refine div_le_div_of_nonneg_right ?_ han.le
    unfold HLNetwork.zMass; push_cast
    exact_mod_cast List.length_filter_le _ _
  obtain ⟨zb, -, φ2, hφ2, hz⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hzmem
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, mkL d (fun t k => g t k) zb, ?_⟩
  have hadm' := adm_comp N hadm (hφ1.comp hφ2)
  have hT : ∀ k, UC (fun i t => (N.path ((x ∘ (φ1 ∘ φ2)) i) ω).T
      ((a ∘ (φ1 ∘ φ2)) i * t) k / (a ∘ (φ1 ∘ φ2)) i) (fun t => g t k) := by
    intro k R ε hε
    have := hφ2.tendsto_atTop.eventually (hg1 R ε hε)
    filter_upwards [this] with i hn t ht
    have h1 := hn t ht
    have h2 := norm_le_pi_norm (f (φ1 (φ2 i)) t - g t) k
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h2
    exact lt_of_le_of_lt h2 h1
  have hz' : ∀ k, Tendsto (fun i =>
      (queueCount (N.states.coordinates ((x ∘ (φ1 ∘ φ2)) i)).1 k : ℝ) /
        (a ∘ (φ1 ∘ φ2)) i) atTop (𝓝 (zb k)) := by
    intro k
    exact ((continuous_apply k).tendsto zb).comp hz
  obtain ⟨hA, hD, hZ, hW, hY⟩ :=
    main_conv N ω hω _ _ hadm' (fun t k => g t k) zb hT hz'
  have hTl : ∀ k (s t : ℝ≥0), |g t k - g s k| ≤ |(t:ℝ) - s| := fun k s t => by
    have := le_trans (norm_le_pi_norm (g t - g s) k) (hgL t s)
    simpa [Real.norm_eq_abs] using this
  exact ⟨sixUOC_of _ _ hA hD hT hZ hW hY,
    mkL_sol N ω hω _ _ hadm' (fun t k => g t k) zb hTl hT hA hD hZ hW hY⟩

end BQ3_P12

open BramsonQueueing.Fluid in
theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) :
    (∀ ω, PrimitiveGood n.primitives ω → ∀ a x, AdmissibleScaling n a x →
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ q : SixPath K J,
        SixUOC (fun i => scaleSix (a (r i)) (n.path (x (r i)) ω)) q ∧ BasicFluid d q) ∧
    Associated n (basicModel d) := by
  refine ⟨BQ3_P12.part1 n, fun ω hω a x hadm => ?_⟩
  obtain ⟨r, hr, q, hq, hb⟩ := BQ3_P12.part1 n ω hω a x hadm
  exact ⟨r, hr, q, hq, hb, trivial⟩
