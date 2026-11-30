-- Prove2me | solution 1 for Peng1990.SMP.simple_dense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:44.781114+00:00
-- url     : https://prove2.me/submissions/887962a2-69fa-4590-903f-162e8fd9679e

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.Dense

noncomputable def avg (f : ℝ → ℝ) (T : ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (N / T) * ∫ s in Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N), f s

noncomputable def S (f : ℝ → ℝ) (T : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k : Fin N, if (k : ℝ) * T / N < s ∧ s ≤ ((k : ℝ) + 1) * T / N then avg f T N k else 0

lemma cell_lt_iff {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (a b : ℝ) :
    a * T / N < b * T / N ↔ a < b := by
  have h : 0 < T / N := div_pos hT (by exact_mod_cast hN)
  rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_iff_of_pos_right h

lemma cell_unique {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) {k l : ℕ} {s : ℝ}
    (hk : (k : ℝ) * T / N < s ∧ s ≤ ((k : ℝ) + 1) * T / N)
    (hl : (l : ℝ) * T / N < s ∧ s ≤ ((l : ℝ) + 1) * T / N) : k = l := by
  have h1 : (k : ℝ) < l + 1 := (cell_lt_iff hT hN _ _).1 (hk.1.trans_le hl.2)
  have h2 : (l : ℝ) < k + 1 := (cell_lt_iff hT hN _ _).1 (hl.1.trans_le hk.2)
  have h1' : k < l + 1 := by exact_mod_cast h1
  have h2' : l < k + 1 := by exact_mod_cast h2
  omega

lemma S_eq_cell (f : ℝ → ℝ) {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) {k : ℕ} (hk : k < N)
    {s : ℝ} (hs : (k : ℝ) * T / N < s ∧ s ≤ ((k : ℝ) + 1) * T / N) :
    S f T N s = avg f T N k := by
  unfold S
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
  · simp only [hs, and_self, if_true]
  · intro b _ hb
    rw [if_neg]
    intro hb'
    apply hb
    exact Fin.ext (cell_unique hT hN hb' hs)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma exists_cell {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    ∃ k < N, (k : ℝ) * T / N < s ∧ s ≤ ((k : ℝ) + 1) * T / N := by
  set x := s * N / T with hx
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := div_pos (mul_pos hs.1 hNpos) hT
  have hxN : x ≤ N := by
    rw [hx, div_le_iff₀ hT]; nlinarith [hs.2]
  have hc1 : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
  have hcN : ⌈x⌉₊ ≤ N := Nat.ceil_le.2 hxN
  refine ⟨⌈x⌉₊ - 1, by omega, ?_, ?_⟩
  · have h1 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
      have := Nat.ceil_lt_add_one hx0.le
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have : ((⌈x⌉₊ - 1 : ℕ) : ℝ) * T / N < x * T / N := (cell_lt_iff hT hN _ _).2 h1
    calc _ < x * T / N := this
      _ = s := by rw [hx]; field_simp
  · have h1 : x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith [Nat.le_ceil x]
    calc s = x * T / N := by rw [hx]; field_simp
      _ ≤ _ := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right h1 (div_pos hT hNpos).le

lemma lintegral_split (F : ℝ → ℝ≥0∞) (T : ℝ) {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    ∫⁻ s in Set.Ioc 0 T, F s =
      ∑ k ∈ Finset.range N, ∫⁻ s in Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N), F s := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ j : ℕ, ∫⁻ s in Set.Ioc 0 ((j : ℝ) * T / N), F s =
      ∑ k ∈ Finset.range j, ∫⁻ s in Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N), F s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : (0 : ℝ) ≤ (j : ℝ) * T / N := by positivity
      have h2 : (j : ℝ) * T / N ≤ ((j : ℝ) + 1) * T / N := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_pos hT hNpos).le
      push_cast
      rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2, lintegral_union measurableSet_Ioc
        (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  have := key N
  rwa [show (N : ℝ) * T / N = T by field_simp] at this

lemma jensen_avg {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hc : c * (b - a) = 1)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b))) (q : ℕ) (hq : 1 ≤ q) :
    ‖c * ∫ s in Set.Ioc a b, f s‖ₑ ^ q ≤
      ENNReal.ofReal c * ∫⁻ s in Set.Ioc a b, ‖f s‖ₑ ^ q := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hc0 : 0 < c := by
    by_contra h; push Not at h; nlinarith
  set ν := volume.restrict (Set.Ioc a b)
  have hν : ν Set.univ = ENNReal.ofReal (b - a) := by
    simp [ν, Real.volume_Ioc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ‖c * ∫ s in Set.Ioc a b, f s‖ₑ ≤ ENNReal.ofReal c * eLpNorm f 1 ν := by
    rw [enorm_mul, Real.enorm_of_nonneg hc0.le, eLpNorm_one_eq_lintegral_enorm]
    gcongr
    exact enorm_integral_le_lintegral_enorm _
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := q)
    (by exact_mod_cast hq) hf
  rw [hν] at h2
  have hqne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqne (by simp)] at h2
  simp only [ENNReal.toReal_one, ENNReal.toReal_natCast] at h2
  set I := ∫⁻ s in Set.Ioc a b, ‖f s‖ₑ ^ q with hI
  have hI' : ∫⁻ x, ‖f x‖ₑ ^ (q : ℝ) ∂ν = I := by
    simp only [I, ENNReal.rpow_natCast]; rfl
  rw [hI'] at h2
  calc ‖c * ∫ s in Set.Ioc a b, f s‖ₑ ^ q
      ≤ (ENNReal.ofReal c * (I ^ (1 / (q : ℝ)) * ENNReal.ofReal (b - a) ^ (1 / 1 - 1 / (q : ℝ))))
          ^ q := by
        gcongr; exact h1.trans (by gcongr)
    _ = ENNReal.ofReal c * I := by
        rw [mul_pow, mul_pow, ← ENNReal.rpow_natCast (I ^ _), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_natCast (ENNReal.ofReal (b - a) ^ _), ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        rw [← ENNReal.ofReal_pow hc0.le, ENNReal.ofReal_rpow_of_pos hL,
          mul_left_comm, mul_comm (ENNReal.ofReal c) I,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have : (1 / 1 - 1 / (q : ℝ)) * q = q - 1 := by field_simp
        rw [this, Real.rpow_sub_one hL.ne', Real.rpow_natCast]
        have hc' : c = 1 / (b - a) := by field_simp; linarith
        rw [hc']; field_simp
        rw [← mul_pow, one_div_mul_cancel hL.ne', one_pow]

lemma avg_succ (f : ℝ → ℝ) (T : ℝ) (N k : ℕ) :
    avg f T N (k + 1) =
      (N / T) * ∫ s in Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N), f s := by
  simp [avg]

lemma avg_jensen {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {T : ℝ} {N : ℕ} (hT : 0 < T)
    (hN : 0 < N) (k : ℕ) (q : ℕ) (hq : 1 ≤ q) :
    ENNReal.ofReal (T / N) * ‖avg f T N (k + 1)‖ₑ ^ q ≤
      ∫⁻ s in Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N), ‖f s‖ₑ ^ q := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [avg_succ]
  have hab : (k : ℝ) * T / N < ((k : ℝ) + 1) * T / N := (cell_lt_iff hT hN _ _).2 (by linarith)
  have hc : (N / T : ℝ) * (((k : ℝ) + 1) * T / N - (k : ℝ) * T / N) = 1 := by
    field_simp; ring
  calc ENNReal.ofReal (T / N) * ‖(N / T : ℝ) * ∫ s in Set.Ioc ((k : ℝ) * T / N)
          (((k : ℝ) + 1) * T / N), f s‖ₑ ^ q
      ≤ ENNReal.ofReal (T / N) * (ENNReal.ofReal (N / T) * ∫⁻ s in Set.Ioc ((k : ℝ) * T / N)
          (((k : ℝ) + 1) * T / N), ‖f s‖ₑ ^ q) := by
        gcongr; exact jensen_avg hab hc hf.restrict q hq
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show T / N * (N / T) = (1 : ℝ) by field_simp, ENNReal.ofReal_one, one_mul]

lemma S_contract {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {T : ℝ} {N : ℕ} (hT : 0 < T)
    (hN : 0 < N) (q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ s in Set.Ioc 0 T, ‖S f T N s‖ₑ ^ q ≤ ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ q := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lintegral_split _ T hT hN, lintegral_split _ T hT hN]
  have hcell : ∀ k ∈ Finset.range N,
      ∫⁻ s in Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N), ‖S f T N s‖ₑ ^ q =
        ENNReal.ofReal (T / N) * ‖avg f T N k‖ₑ ^ q := by
    intro k hk
    rw [setLIntegral_congr_fun measurableSet_Ioc
      (fun s hs => by rw [S_eq_cell f hT hN (Finset.mem_range.1 hk) hs])]
    rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
    congr 2; field_simp; ring
  rw [Finset.sum_congr rfl hcell]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0 : avg f T (n + 1) 0 = 0 := by simp [avg]
  rw [h0, enorm_zero, zero_pow (by omega), mul_zero, add_zero]
  exact le_trans (Finset.sum_le_sum fun k _ => avg_jensen hf hT hN k q hq) le_self_add

lemma avg_sub {f g : ℝ → ℝ} {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (k : ℕ) (hk : k ≤ N)
    (hf : IntegrableOn f (Set.Ioc 0 T)) (hg : IntegrableOn g (Set.Ioc 0 T)) :
    avg (fun s => f s - g s) T N k = avg f T N k - avg g T N k := by
  unfold avg
  split_ifs with h0
  · simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N) ⊆ Set.Ioc 0 T := by
    apply Set.Ioc_subset_Ioc
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have : 0 ≤ (k : ℝ) - 1 := by linarith
      positivity
    · rw [div_le_iff₀ hNpos]
      have : (k : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith
  rw [integral_sub (hf.mono_set hsub) (hg.mono_set hsub), mul_sub]

lemma S_sub {f g : ℝ → ℝ} {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hf : IntegrableOn f (Set.Ioc 0 T)) (hg : IntegrableOn g (Set.Ioc 0 T)) (s : ℝ) :
    S (fun s => f s - g s) T N s = S f T N s - S g T N s := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs
  · exact avg_sub hT hN k k.2.le hf hg
  · simp

lemma S_measurable (f : ℝ → ℝ) (T : ℝ) (N : ℕ) : Measurable (S f T N) := by
  unfold S
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact Measurable.ite (measurableSet_Ioc (a := (k : ℝ) * T / N) (b := ((k : ℝ) + 1) * T / N))
    measurable_const measurable_const

lemma S_tendsto_cont {g : ℝ → ℝ} (hg : UniformContinuous g) {T : ℝ} (hT : 0 < T) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) : Tendsto (fun N : ℕ => S g T N s) atTop (𝓝 (g s)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1 hg (η / 2) (by positivity)
  have hmin : 0 < min δ s := lt_min hδ hs.1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * T / min δ s)
  refine ⟨N0, fun N hN => ?_⟩
  have hN0pos : 0 < (N0 : ℝ) := lt_of_le_of_lt (by positivity) hN0
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := hN0pos.trans_le hNr
  have hN' : 0 < N := by exact_mod_cast hNpos
  have h2h : 2 * (T / N) < min δ s := by
    rw [div_lt_iff₀ hmin] at hN0
    rw [← mul_div_assoc, div_lt_iff₀ hNpos]
    nlinarith
  obtain ⟨k, hkN, hk⟩ := exists_cell hT hN' hs
  have hk1 : k ≠ 0 := by
    rintro rfl
    have : s ≤ T / N := by simpa using hk.2
    have : T / N ≤ 2 * (T / N) := by linarith [div_pos hT hNpos]
    linarith [min_le_right δ s]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [S_eq_cell g hT hN' hkN hk, avg_succ, Real.dist_eq]
  push_cast at hk
  set a := (j : ℝ) * T / N with ha
  set b := ((j : ℝ) + 1) * T / N with hb
  have hba : b - a = T / N := by rw [ha, hb]; field_simp; ring
  have hint : IntegrableOn g (Set.Ioc a b) := hg.continuous.integrableOn_Ioc
  have hvol : volume.real (Set.Ioc a b) = T / N := by
    rw [Real.volume_real_Ioc_of_le (by linarith [div_pos hT hNpos]), hba]
  have heq : (N / T) * (∫ x in Set.Ioc a b, g x) - g s =
      (N / T) * ∫ x in Set.Ioc a b, (g x - g s) := by
    rw [integral_sub hint (integrableOn_const (by simp [Real.volume_Ioc])), setIntegral_const,
      smul_eq_mul, hvol]
    field_simp
  rw [heq, abs_mul, abs_of_pos (div_pos hNpos hT)]
  have hbound : ‖∫ x in Set.Ioc a b, (g x - g s)‖ ≤ η / 2 * volume.real (Set.Ioc a b) := by
    refine norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioc]) (fun x hx => ?_)
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδg ?_).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.2, hk.1] : 0 < s - x)]
    have : s - x < 2 * (T / N) := by
      have h1 : s ≤ ((j : ℝ) + 1 + 1) * T / N := hk.2
      have h2 : a < x := hx.1
      have : ((j : ℝ) + 1 + 1) * T / N - a = 2 * (T / N) := by rw [ha]; field_simp; ring
      linarith
    linarith [min_le_left δ s]
  rw [Real.norm_eq_abs, hvol] at hbound
  calc N / T * |∫ x in Set.Ioc a b, (g x - g s)| ≤ N / T * (η / 2 * (T / N)) := by gcongr
    _ = η / 2 := by field_simp
    _ < η := by linarith

lemma avg_bound {g : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) {T : ℝ} (hT : 0 < T) (N k : ℕ) :
    |avg g T N k| ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold avg
  split_ifs with h0
  · simpa using hM0
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simpa using hM0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : volume.real (Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N)) = T / N := by
    rw [Real.volume_real_Ioc, show (k : ℝ) * T / N - ((k : ℝ) - 1) * T / N = T / N by field_simp; ring,
      max_eq_left (div_pos hT hNpos).le]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g)
    (s := Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N)) (C := M)
    (by simp [Real.volume_Ioc]) (fun x _ => hM x)
  rw [hvol, Real.norm_eq_abs] at hb
  rw [abs_mul, abs_of_pos (div_pos hNpos hT)]
  calc N / T * |∫ x in Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N), g x|
      ≤ N / T * (M * (T / N)) := by gcongr
    _ = M := by field_simp

lemma S_bound {g : ℝ → ℝ} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) {T : ℝ} (hT : 0 < T) (N : ℕ) (s : ℝ) :
    ‖S g T N s‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases h : ∃ k : Fin N, (k : ℝ) * T / N < s ∧ s ≤ ((k : ℝ) + 1) * T / N
  · obtain ⟨k, hk⟩ := h
    have hN : 0 < N := Fin.pos k
    rw [S_eq_cell g hT hN k.2 hk, Real.norm_eq_abs]
    exact avg_bound hM hT N k
  · push Not at h
    have : S g T N s = 0 := by
      unfold S
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [if_neg]
      intro hk; exact absurd hk.2 (not_le.2 (h k hk.1))
    rw [this, norm_zero]; exact hM0

lemma S_lintegral_tendsto_cont {g : ℝ → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g)
    {T : ℝ} (hT : 0 < T) (q : ℕ) (hq : 1 ≤ q) :
    Tendsto (fun N : ℕ => ∫⁻ s in Set.Ioc 0 T, ‖S g T N s - g s‖ₑ ^ q) atTop (𝓝 0) := by
  have hu : UniformContinuous g := hgs.uniformContinuous_of_continuous hgc
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support hgs
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 T))
    (F := fun N : ℕ => fun s => ‖S g T N s - g s‖ₑ ^ q) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal (2 * M) ^ q)
    (fun N => ((S_measurable g T N).sub hgc.measurable).enorm.pow_const q)
    (fun N => ae_of_all _ (fun s => by
      simp only
      gcongr
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      calc ‖S g T N s - g s‖ ≤ ‖S g T N s‖ + ‖g s‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (S_bound hM hT N s) (hM s)
        _ = 2 * M := by ring))
    (by simp [lintegral_const, Real.volume_Ioc, ENNReal.mul_eq_top])
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ (fun s hs => ?_)
      have h1 := ((S_tendsto_cont hu hT hs).sub_const (g s)).enorm
      rw [sub_self, enorm_zero] at h1
      have h2 := ENNReal.Tendsto.pow (n := q) h1
      rwa [zero_pow (by omega)] at h2)
  simpa using hlim

lemma lint_eq (F : ℝ → ℝ) (μ : Measure ℝ) (q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ x, ‖F x‖ₑ ^ q ∂μ = eLpNorm F q μ ^ q := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := μ) (p := (q : ℝ≥0))
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq))
  simp only [NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.coe_natCast] at h
  exact h.symm

lemma eLpNorm_le_of_lint {F G : ℝ → ℝ} {μ : Measure ℝ} {q : ℕ} (hq : 1 ≤ q)
    (h : ∫⁻ x, ‖F x‖ₑ ^ q ∂μ ≤ ∫⁻ x, ‖G x‖ₑ ^ q ∂μ) : eLpNorm F q μ ≤ eLpNorm G q μ := by
  rw [lint_eq F μ q hq, lint_eq G μ q hq] at h
  exact (ENNReal.pow_le_pow_left_iff (by omega)).1 h

lemma tendsto_eLpNorm_of_lint {F : ℕ → ℝ → ℝ} {μ : Measure ℝ} {q : ℕ} (hq : 1 ≤ q)
    (h : Tendsto (fun N => ∫⁻ x, ‖F N x‖ₑ ^ q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm (F N) q μ) atTop (𝓝 0) := by
  simp_rw [lint_eq _ μ q hq] at h
  have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / (q : ℝ))) :=
    ENNReal.continuous_rpow_const
  have := (hc.tendsto 0).comp h
  have hq0 : (0 : ℝ) < 1 / (q : ℝ) := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  rw [ENNReal.zero_rpow_of_pos hq0] at this
  refine this.congr (fun N => ?_)
  simp only [Function.comp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  rw [mul_one_div_cancel (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq) : (q : ℝ) ≠ 0),
    ENNReal.rpow_one]

lemma S_contract_eLp {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {T : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 0 < N) (q : ℕ) (hq : 1 ≤ q) :
    eLpNorm (S f T N) q (volume.restrict (Set.Ioc 0 T)) ≤
      eLpNorm f q (volume.restrict (Set.Ioc 0 T)) :=
  eLpNorm_le_of_lint hq (S_contract hf hT hN q hq)

lemma S_tendsto_Lq {f : ℝ → ℝ} (hfm : StronglyMeasurable f) {T : ℝ} (hT : 0 < T) (q : ℕ)
    (hq : 1 ≤ q) (hf : MemLp f q (volume.restrict (Set.Ioc 0 T))) :
    Tendsto (fun N : ℕ => eLpNorm (fun s => S f T N s - f s) q (volume.restrict (Set.Ioc 0 T)))
      atTop (𝓝 0) := by
  set μ := volume.restrict (Set.Ioc 0 T) with hμ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hε3 : ε / 3 ≠ 0 := by simp [hε.ne']
  have hfi : MemLp ((Set.Ioc 0 T).indicator f) q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc).2 hf
  obtain ⟨g, hgs, hfg, hgc, -⟩ := hfi.exists_hasCompactSupport_eLpNorm_sub_le hqtop hε3
  have hfg' : eLpNorm (fun s => f s - g s) q μ ≤ ε / 3 := by
    calc eLpNorm (fun s => f s - g s) q μ = eLpNorm ((Set.Ioc 0 T).indicator f - g) q μ := by
          apply eLpNorm_congr_ae
          rw [hμ, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ (fun s hs => by simp [Set.indicator_of_mem hs])
      _ ≤ eLpNorm ((Set.Ioc 0 T).indicator f - g) q volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ε / 3 := hfg
  have hg_lim := tendsto_eLpNorm_of_lint (μ := μ) hq (S_lintegral_tendsto_cont hgc hgs hT q hq)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hg_lim) (ε / 3) (by simp [hε.ne']),
    eventually_gt_atTop 0] with N hN hN0
  have hfi1 : IntegrableOn f (Set.Ioc 0 T) := hf.integrable hq1
  have hgi : IntegrableOn g (Set.Ioc 0 T) := hgc.integrableOn_Ioc
  have hdecomp : (fun s => S f T N s - f s) = (S (fun x => f x - g x) T N) +
      ((fun s => S g T N s - g s) + (fun s => g s - f s)) := by
    funext s
    simp only [Pi.add_apply, S_sub hT hN0 hfi1 hgi]
    ring
  have hm1 : AEStronglyMeasurable (fun x => f x - g x) volume :=
    (hfm.sub hgc.stronglyMeasurable).aestronglyMeasurable
  rw [hdecomp]
  calc eLpNorm (S (fun x => f x - g x) T N + ((fun s => S g T N s - g s) + fun s => g s - f s)) q μ
      ≤ eLpNorm (S (fun x => f x - g x) T N) q μ +
          (eLpNorm (fun s => S g T N s - g s) q μ + eLpNorm (fun s => g s - f s) q μ) := by
        refine (eLpNorm_add_le (S_measurable _ T N).aestronglyMeasurable ?_ hq1).trans ?_
        · exact (((S_measurable _ T N).sub hgc.measurable).aestronglyMeasurable.add
            (hgc.stronglyMeasurable.sub hfm).aestronglyMeasurable)
        · gcongr
          exact eLpNorm_add_le ((S_measurable _ T N).sub hgc.measurable).aestronglyMeasurable
            (hgc.stronglyMeasurable.sub hfm).aestronglyMeasurable hq1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        gcongr
        · exact (S_contract_eLp hm1 hT hN0 q hq).trans hfg'
        · have := eLpNorm_sub_comm g f (p := (q : ℝ≥0∞)) (μ := μ)
          exact (le_of_eq this).trans hfg'
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

section Process

lemma jointMeas {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0 → Ω → ℝ} {c : ℝ≥0}
    (hH : StronglyMeasurable (fun p : Set.Iic c × Ω => H p.1 p.2)) :
    StronglyMeasurable (fun p : ℝ × Ω => H (min p.1.toNNReal c) p.2) := by
  have hφ : Measurable (fun p : ℝ × Ω =>
      ((⟨min p.1.toNNReal c, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic c), p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.subtype_mk ((measurable_real_toNNReal.comp measurable_fst).min measurable_const)
  exact hH.comp_measurable hφ

lemma intMeas {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0 → Ω → ℝ} {c : ℝ≥0}
    (hH : StronglyMeasurable (fun p : Set.Iic c × Ω => H p.1 p.2)) (μ : Measure ℝ) [SFinite μ] :
    StronglyMeasurable (fun ω => ∫ x, H (min x.toNNReal c) ω ∂μ) :=
  (jointMeas hH).integral_prod_left'

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable def path (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ → ℝ :=
  fun x => H (min x.toNNReal T) ω

lemma prog_mono {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H)
    (c : ℝ≥0) : StronglyMeasurable (fun p : Set.Iic c × Ω => H p.1 p.2) :=
  (hH c).mono (sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.le c)) _)

lemma path_joint {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H)
    (T : ℝ≥0) : StronglyMeasurable (fun p : Ω × ℝ => path H T p.1 p.2) :=
  (jointMeas (prog_mono hH T)).comp_measurable measurable_swap

lemma path_meas {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H)
    (T : ℝ≥0) (ω : Ω) : StronglyMeasurable (path H T ω) :=
  (jointMeas (prog_mono hH T)).comp_measurable measurable_prodMk_right

lemma path_eq {H : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (ω : Ω) {x : ℝ} (hx : x ≤ T) :
    path H T ω x = H x.toNNReal ω := by
  simp only [path]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hx)]

lemma avg_meas {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H)
    (T : ℝ≥0) (N k : ℕ) : Measurable (fun ω => avg (path H T ω) T N k) := by
  unfold avg
  split_ifs
  · exact measurable_const
  · exact ((intMeas (prog_mono hH T) _).const_mul _).measurable

lemma xi_meas {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyProgressive 𝓕 H) (N k : ℕ) (hk : k ≤ N) (hN : 0 < N) :
    StronglyMeasurable[𝓕 ((k : ℝ≥0) * T / (N : ℝ≥0))] (fun ω => avg (path H T ω) T N k) := by
  set c : ℝ≥0 := (k : ℝ≥0) * T / (N : ℝ≥0) with hcdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (c : ℝ) = (k : ℝ) * T / N := by simp [c]
  have hcT : c ≤ T := by
    rw [← NNReal.coe_le_coe, hc, div_le_iff₀ hNpos]
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    nlinarith [T.coe_nonneg]
  unfold avg
  split_ifs with h0
  · exact stronglyMeasurable_const
  refine StronglyMeasurable.const_mul ?_ _
  have heq : (fun ω => ∫ s in Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N), path H T ω s) =
      fun ω => ∫ s in Set.Ioc (((k : ℝ) - 1) * T / N) ((k : ℝ) * T / N), H (min s.toNNReal c) ω := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    simp only [path]
    have h1 : s.toNNReal ≤ c := by rw [Real.toNNReal_le_iff_le_coe, hc]; exact hs.2
    rw [min_eq_left h1, min_eq_left (h1.trans hcT)]
  rw [heq]
  exact @intMeas Ω (𝓕 c) H c (hH c) _ _

lemma pow_sub_le (a b : ℝ) (q : ℕ) : ‖a - b‖ₑ ^ q ≤ 2 ^ q * (‖a‖ₑ ^ q + ‖b‖ₑ ^ q) := by
  calc ‖a - b‖ₑ ^ q ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ q := by
        gcongr
        calc ‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := enorm_sub_le
          _ ≤ max ‖a‖ₑ ‖b‖ₑ + max ‖a‖ₑ ‖b‖ₑ := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max ‖a‖ₑ ‖b‖ₑ := by rw [two_mul]
    _ = 2 ^ q * max ‖a‖ₑ ‖b‖ₑ ^ q := mul_pow _ _ _
    _ ≤ 2 ^ q * (‖a‖ₑ ^ q + ‖b‖ₑ ^ q) := by
        gcongr
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

lemma xi_bound {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyProgressive 𝓕 H) (N k : ℕ) (hk : k ≤ N) (q : ℕ) (hq : 1 ≤ q) (ω : Ω) :
    ‖avg (path H T ω) T N k‖ₑ ^ q ≤
      ENNReal.ofReal (N / T) * ∫⁻ s in Set.Icc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ q := by
  rcases k with _ | k
  · simp [avg, zero_pow (show q ≠ 0 by omega)]
  rcases eq_zero_or_pos T with hT | hT
  · subst hT; simp [avg, zero_pow (show q ≠ 0 by omega)]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hj := avg_jensen (path_meas hH T ω).aestronglyMeasurable hT' hN k q hq
  have hsub : Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N) ⊆ Set.Icc (0 : ℝ) T := by
    intro x hx
    refine ⟨le_trans (by positivity) hx.1.le, hx.2.trans ?_⟩
    rw [div_le_iff₀ hNpos]
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    nlinarith [T.coe_nonneg]
  have hcell : ∫⁻ s in Set.Ioc ((k : ℝ) * T / N) (((k : ℝ) + 1) * T / N), ‖path H T ω s‖ₑ ^ q ≤
      ∫⁻ s in Set.Icc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ q := by
    refine (lintegral_mono_set hsub).trans (le_of_eq ?_)
    exact setLIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [path_eq ω hs.2])
  calc ‖avg (path H T ω) T N (k + 1)‖ₑ ^ q
      = ENNReal.ofReal (N / T) * (ENNReal.ofReal (T / N) * ‖avg (path H T ω) T N (k + 1)‖ₑ ^ q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show (N / T : ℝ) * (T / N) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr; exact hj.trans hcell

lemma xi_lintegral_lt_top {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H) (N k : ℕ) (hk : k ≤ N) (q : ℕ)
    (hq : 1 ≤ q)
    (hfin : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ q ∂volume ∂P < ⊤) :
    ∫⁻ ω, ‖avg (path H T ω) T N k‖ₑ ^ q ∂P < ⊤ := by
  calc ∫⁻ ω, ‖avg (path H T ω) T N k‖ₑ ^ q ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (N / T) * (∫⁻ s in Set.Icc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ q) ∂P :=
        lintegral_mono (fun ω => xi_bound hH N k hk q hq ω)
    _ = ENNReal.ofReal (N / T) * ∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ q) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

noncomputable def mkSimple {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hH : L2F 𝓕 P T H) (m : ℕ) : SimpleIntegrand 𝓕 P T where
  r := m + 1
  t := fun i => ((i : ℕ) : ℝ≥0) * T / ((m + 1 : ℕ) : ℝ≥0)
  mono := by
    intro i j hij
    simp only
    have : ((i : ℕ) : ℝ≥0) ≤ ((j : ℕ) : ℝ≥0) := by exact_mod_cast hij
    gcongr
  start := by simp
  finish := by
    simp only [Fin.val_last]
    have : ((m + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
    field_simp
  ξ := fun i ω => avg (path H T ω) T (m + 1) i
  meas := fun i => xi_meas hH.1 (m + 1) i (by omega) (by omega)
  sq := fun i => xi_lintegral_lt_top hH.1 (m + 1) i (by omega) 2 (by norm_num) hH.2

lemma mkSimple_eval {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH : L2F 𝓕 P T H) (m : ℕ) (ω : Ω) (x : ℝ) :
    (mkSimple H hH m).eval x.toNNReal ω = S (path H T ω) T (m + 1) x := by
  simp only [SimpleIntegrand.eval, mkSimple, S]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine if_congr ?_ rfl rfl
  rw [Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
  simp only [Fin.val_castSucc, Fin.val_succ]
  push_cast
  exact Iff.rfl

end Process

end Peng1990.SMP.Dense

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

open Peng1990.SMP.Dense in

theorem simple_dense {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hH : L2F 𝓕 P T H) :
    ∃ Hs : ℕ → SimpleIntegrand 𝓕 P T, ∀ q : ℕ, 1 ≤ q → LmF 𝓕 P T q H →
      (∀ m i, MemLp ((Hs m).ξ i) q P) ∧
      Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ q ∂volume ∂P) atTop (𝓝 0) := by
  refine ⟨mkSimple H hH, fun q hq hHq => ⟨fun m i => ?_, ?_⟩⟩
  · have hi : (i : ℕ) < m + 1 := i.isLt
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
    refine ⟨((xi_meas hH.1 (m + 1) i (by omega) (by omega)).mono (𝓕.le _)).aestronglyMeasurable,
      ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 (ENNReal.natCast_ne_top q)]
    simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    exact xi_lintegral_lt_top hH.1 (m + 1) i (by omega) q hq hHq.2
  rcases eq_zero_or_pos T with hT | hT
  · subst hT
    have h0 : ∀ m ω, ∫⁻ s in Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ),
        ‖(mkSimple H hH m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ q = 0 := by
      intro m ω
      exact setLIntegral_measure_zero _ _ (by simp)
    simp only [h0, lintegral_zero]
    exact tendsto_const_nhds
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set μ := volume.restrict (Set.Ioc (0 : ℝ) T) with hμ
  set G : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    ∫⁻ s, ‖S (path H T ω) T (m + 1) s - path H T ω s‖ₑ ^ q ∂μ with hG
  have hAG : ∀ m ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      ‖(mkSimple H hH m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ q = G m ω := by
    intro m ω
    rw [setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := (T : ℝ))).symm]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    rw [mkSimple_eval hH m ω s, path_eq ω hs.2]
  simp_rw [hAG]

  have hIoc : ∀ ω, ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ ≤
      ∫⁻ s in Set.Icc (0 : ℝ) T, ‖H s.toNNReal ω‖ₑ ^ q := by
    intro ω
    refine (lintegral_mono_set Set.Ioc_subset_Icc_self).trans (le_of_eq ?_)
    exact setLIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [path_eq ω hs.2])
  have hpj := path_joint hH.1 T
  have hSj : ∀ N, Measurable (fun p : Ω × ℝ => S (path H T p.1) T N p.2) := by
    intro N
    unfold S
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact Measurable.ite (measurable_snd (measurableSet_Ioc (a := (k : ℝ) * T / N)
      (b := ((k : ℝ) + 1) * T / N))) ((avg_meas hH.1 T N k).comp measurable_fst) measurable_const
  have hGm : ∀ m, Measurable (G m) := fun m =>
    (((hSj (m + 1)).sub hpj.measurable).enorm.pow_const q).lintegral_prod_right'
  have hPm : Measurable (fun ω => ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ) :=
    (hpj.measurable.enorm.pow_const q).lintegral_prod_right'
  have hbound : ∀ m ω, G m ω ≤ 2 ^ (q + 1) * ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ := by
    intro m ω
    have hc := S_contract (path_meas hH.1 T ω).aestronglyMeasurable hT' (by omega : 0 < m + 1) q hq
    calc G m ω ≤ ∫⁻ s, 2 ^ q * (‖S (path H T ω) T (m + 1) s‖ₑ ^ q + ‖path H T ω s‖ₑ ^ q) ∂μ :=
          lintegral_mono (fun s => pow_sub_le _ _ q)
      _ = 2 ^ q * (∫⁻ s, ‖S (path H T ω) T (m + 1) s‖ₑ ^ q ∂μ + ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left
            ((S_measurable _ T (m + 1)).enorm.pow_const q)]
      _ ≤ 2 ^ q * (∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ + ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ) := by
          gcongr
      _ = 2 ^ (q + 1) * ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ := by ring
  have hfinP : ∫⁻ ω, ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ ∂P ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono hIoc) hHq.2).ne
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := P) (F := G) (f := fun _ => 0)
    (fun ω => 2 ^ (q + 1) * ∫⁻ s, ‖path H T ω s‖ₑ ^ q ∂μ) hGm
    (fun m => ae_of_all _ (hbound m))
    (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hfinP)
    (by
      filter_upwards [ae_lt_top hPm hfinP] with ω hω
      have hmem : MemLp (path H T ω) q μ := by
        refine ⟨(path_meas hH.1 T ω).aestronglyMeasurable, ?_⟩
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
          (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)) (ENNReal.natCast_ne_top q)]
        simpa only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] using hω
      have h1 := (S_tendsto_Lq (path_meas hH.1 T ω) hT' q hq hmem).comp (tendsto_add_atTop_nat 1)
      have h2 := ENNReal.Tendsto.pow (n := q) h1
      rw [zero_pow (by omega)] at h2
      refine h2.congr (fun m => ?_)
      simp only [Function.comp, G]
      rw [lint_eq _ μ q hq])
  simpa using hlim

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ≥0} (H : ℝ≥0 → Ω → ℝ) (hH : Peng1990.SMP.L2F 𝓕 P T H) :
    ∃ Hs : ℕ → SimpleIntegrand 𝓕 P T, ∀ q : ℕ, 1 ≤ q → LmF 𝓕 P T q H →
      (∀ m i, MemLp ((Hs m).ξ i) q P) ∧
      Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ q ∂volume ∂P) atTop (𝓝 0) := by
  apply Peng1990.SMP.simple_dense <;> assumption

