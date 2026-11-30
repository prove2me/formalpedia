-- Prove2me | solution 1 for PhyloCSP.theorem_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:15:07.196405+00:00
-- url     : https://prove2.me/submissions/606d463f-65eb-4eb4-8a39-41a63f06aeb3

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.T81Aux

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

lemma integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  (MemLp.of_bound (p := 1) hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))).integrable le_rfl

lemma sq_integral_le {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))
  have h := ProbabilityTheory.variance_nonneg f P
  rw [ProbabilityTheory.variance_eq_sub hL] at h
  simp only [Pi.pow_apply] at h
  linarith

variable (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
include hX

/-- second moments: `E[g(X_k) g(X_l)]` only depends on whether `k = l`. -/
lemma moment_eq (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (g : ℝ → ℝ) (hg : Measurable g) (k l : ℕ) :
    ∫ ω, g (X k ω) * g (X l ω) ∂P =
      if k = l then ∫ ω, g (X 0 ω) * g (X 0 ω) ∂P else ∫ ω, g (X 0 ω) * g (X 1 ω) ∂P := by
  split_ifs with hkl
  · subst hkl
    have e1 : ∫ ω, g (X k ω) * g (X k ω) ∂P = ∫ y, g y * g y ∂(P.map (X k)) := by
      rw [integral_map (hX k).aemeasurable (show Measurable (fun y => g y * g y) from hg.mul hg).aestronglyMeasurable]
    have e2 : ∫ ω, g (X 0 ω) * g (X 0 ω) ∂P = ∫ y, g y * g y ∂(P.map (X 0)) := by
      rw [integral_map (hX 0).aemeasurable (show Measurable (fun y => g y * g y) from hg.mul hg).aestronglyMeasurable]
    rw [e1, e2, h1 k 0]
  · have hm : Measurable (fun p : ℝ × ℝ => g p.1 * g p.2) :=
      (hg.comp measurable_fst).mul (hg.comp measurable_snd)
    have e1 : ∫ ω, g (X k ω) * g (X l ω) ∂P =
        ∫ p, g p.1 * g p.2 ∂(P.map (fun ω => (X k ω, X l ω))) := by
      rw [integral_map ((hX k).prodMk (hX l)).aemeasurable hm.aestronglyMeasurable]
    have e2 : ∫ ω, g (X 0 ω) * g (X 1 ω) ∂P =
        ∫ p, g p.1 * g p.2 ∂(P.map (fun ω => (X 0 ω, X 1 ω))) := by
      rw [integral_map ((hX 0).prodMk (hX 1)).aemeasurable hm.aestronglyMeasurable]
    rw [e1, e2, h2 k l 0 1 hkl (by decide)]


omit hX in
/-- block average of `g` along the indices `q 0, …, q (K-1)` of a sequence `y`. -/
noncomputable def avg (g : ℝ → ℝ) (q : ℕ → ℕ) (K : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ s ∈ Finset.range K, g (y (q s))

omit [IsProbabilityMeasure P] in
lemma integrable_gg (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    [IsFiniteMeasure P] (k l : ℕ) : Integrable (fun ω => g (X k ω) * g (X l ω)) P := by
  refine (MemLp.of_bound (p := 1) ((hg.comp (hX k)).mul (hg.comp (hX l))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun ω => ?_))).integrable le_rfl
  simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (hg0 _) (hg0 _))]
  exact mul_le_one₀ (hg1 _) (hg0 _) (hg1 _)

lemma sq_diff (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (p q : ℕ → ℕ) (hp : Function.Injective p) (hq : Function.Injective q) (K : ℕ) (hK : 0 < K) :
    ∫ ω, (avg g p K (fun t => X t ω) - avg g q K (fun t => X t ω)) ^ 2 ∂P ≤ 2 / K := by
  set a := ∫ ω, g (X 0 ω) * g (X 0 ω) ∂P with ha_def
  set b := ∫ ω, g (X 0 ω) * g (X 1 ω) ∂P with hb_def
  have hb : 0 ≤ b := integral_nonneg (fun ω => mul_nonneg (hg0 _) (hg0 _))
  have ha : a ≤ 1 := by
    have : a ≤ ∫ _ω, (1 : ℝ) ∂P :=
      integral_mono (integrable_gg P X hX g hg hg0 hg1 0 0) (integrable_const 1)
        (fun ω => mul_le_one₀ (hg1 _) (hg0 _) (hg1 _))
    simpa using this
  have hm := moment_eq P X hX h1 h2 g hg
  have hI := integrable_gg P X hX g hg hg0 hg1
  let e : ℕ → ℕ → ℝ := fun s t =>
    (if p s = p t then 1 else 0) - (if p s = q t then 1 else 0) - (if q s = p t then 1 else 0) +
      (if q s = q t then 1 else 0)
  have hpt : ∀ s t, ∫ ω, (g (X (p s) ω) - g (X (q s) ω)) * (g (X (p t) ω) - g (X (q t) ω)) ∂P =
      (a - b) * e s t := by
    intro s t
    have hexp : (fun ω => (g (X (p s) ω) - g (X (q s) ω)) * (g (X (p t) ω) - g (X (q t) ω))) =
        fun ω => g (X (p s) ω) * g (X (p t) ω) - g (X (p s) ω) * g (X (q t) ω) -
          g (X (q s) ω) * g (X (p t) ω) + g (X (q s) ω) * g (X (q t) ω) := by
      funext ω; ring
    rw [hexp, integral_add, integral_sub, integral_sub, hm (p s) (p t), hm (p s) (q t),
      hm (q s) (p t), hm (q s) (q t)]
    · simp only [e]
      split_ifs <;> ring
    all_goals first | exact hI _ _ | exact (hI _ _).sub (hI _ _) |
      exact ((hI _ _).sub (hI _ _)).sub (hI _ _)
  have hpoint : ∀ ω, (avg g p K (fun t => X t ω) - avg g q K (fun t => X t ω)) ^ 2 =
      (1 / (K : ℝ)) ^ 2 * ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range K,
        (g (X (p s) ω) - g (X (q s) ω)) * (g (X (p t) ω) - g (X (q t) ω)) := by
    intro ω
    simp only [avg]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_pow,
      pow_two (∑ s ∈ Finset.range K, (g (X (p s) ω) - g (X (q s) ω))), Finset.sum_mul_sum]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finset_sum _ (fun s _ => integrable_finset_sum _
    (fun t _ => by
      have hexp : (fun ω => (g (X (p s) ω) - g (X (q s) ω)) * (g (X (p t) ω) - g (X (q t) ω))) =
        fun ω => g (X (p s) ω) * g (X (p t) ω) - g (X (p s) ω) * g (X (q t) ω) -
          g (X (q s) ω) * g (X (p t) ω) + g (X (q s) ω) * g (X (q t) ω) := by
        funext ω; ring
      rw [hexp]; exact ((hI _ _).sub (hI _ _) |>.sub (hI _ _)).add (hI _ _)))]
  have hsum : ∀ s ∈ Finset.range K, ∫ ω, ∑ t ∈ Finset.range K,
      (g (X (p s) ω) - g (X (q s) ω)) * (g (X (p t) ω) - g (X (q t) ω)) ∂P =
      (a - b) * ∑ t ∈ Finset.range K, e s t := by
    intro s _
    rw [integral_finset_sum]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => hpt s t)
    · intro t _
      have hexp : (fun ω => (g (X (p s) ω) - g (X (q s) ω)) * (g (X (p t) ω) - g (X (q t) ω))) =
        fun ω => g (X (p s) ω) * g (X (p t) ω) - g (X (p s) ω) * g (X (q t) ω) -
          g (X (q s) ω) * g (X (p t) ω) + g (X (q s) ω) * g (X (q t) ω) := by
        funext ω; ring
      rw [hexp]; exact ((hI _ _).sub (hI _ _) |>.sub (hI _ _)).add (hI _ _)
  rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
  -- bounds on the row sums of e
  have hrow : ∀ s ∈ Finset.range K, 0 ≤ ∑ t ∈ Finset.range K, e s t ∧
      ∑ t ∈ Finset.range K, e s t ≤ 2 := by
    intro s hs
    have c1 : ∑ t ∈ Finset.range K, (if p s = p t then (1 : ℝ) else 0) = 1 := by
      simp_rw [hp.eq_iff]; rw [Finset.sum_ite_eq]; simp [hs]
    have c4 : ∑ t ∈ Finset.range K, (if q s = q t then (1 : ℝ) else 0) = 1 := by
      simp_rw [hq.eq_iff]; rw [Finset.sum_ite_eq]; simp [hs]
    have c2 : ∑ t ∈ Finset.range K, (if p s = q t then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have : ((Finset.range K).filter (fun t => p s = q t)).card ≤ 1 :=
        Finset.card_le_one.mpr (fun x hx y hy => by
          simp only [Finset.mem_filter] at hx hy; exact hq (hx.2.symm.trans hy.2))
      exact_mod_cast this
    have c3 : ∑ t ∈ Finset.range K, (if q s = p t then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have : ((Finset.range K).filter (fun t => q s = p t)).card ≤ 1 :=
        Finset.card_le_one.mpr (fun x hx y hy => by
          simp only [Finset.mem_filter] at hx hy; exact hp (hx.2.symm.trans hy.2))
      exact_mod_cast this
    have c2' : 0 ≤ ∑ t ∈ Finset.range K, (if p s = q t then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
    have c3' : 0 ≤ ∑ t ∈ Finset.range K, (if q s = p t then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
    have : ∑ t ∈ Finset.range K, e s t =
        ∑ t ∈ Finset.range K, (if p s = p t then (1 : ℝ) else 0) -
        ∑ t ∈ Finset.range K, (if p s = q t then (1 : ℝ) else 0) -
        ∑ t ∈ Finset.range K, (if q s = p t then (1 : ℝ) else 0) +
        ∑ t ∈ Finset.range K, (if q s = q t then (1 : ℝ) else 0) := by
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [this, c1, c4]; constructor <;> linarith
  have hE0 : 0 ≤ ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range K, e s t :=
    Finset.sum_nonneg (fun s hs => (hrow s hs).1)
  have hE1 : ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range K, e s t ≤ 2 * K := by
    calc _ ≤ ∑ s ∈ Finset.range K, (2 : ℝ) := Finset.sum_le_sum (fun s hs => (hrow s hs).2)
      _ = 2 * K := by simp [mul_comm]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have key : (a - b) * ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range K, e s t ≤ 2 * K := by
    rcases le_or_gt (a - b) 0 with h | h
    · nlinarith
    · nlinarith
  calc (1 / (K : ℝ)) ^ 2 * ((a - b) * ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range K, e s t)
      ≤ (1 / (K : ℝ)) ^ 2 * (2 * (K : ℝ)) := by gcongr
    _ = 2 / (K : ℝ) := by field_simp


omit hX in
lemma avg_nonneg (g : ℝ → ℝ) (hg0 : ∀ x, 0 ≤ g x) (q : ℕ → ℕ) (K : ℕ) (y : ℕ → ℝ) :
    0 ≤ avg g q K y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => hg0 _))

omit hX in
lemma avg_le_one (g : ℝ → ℝ) (hg1 : ∀ x, g x ≤ 1) (q : ℕ → ℕ) (K : ℕ) (y : ℕ → ℝ) :
    avg g q K y ≤ 1 := by
  unfold avg
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  · have hK : (0 : ℝ) < K := by exact_mod_cast h
    have : ∑ s ∈ Finset.range K, g (y (q s)) ≤ K := by
      calc _ ≤ ∑ s ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => hg1 _)
        _ = K := by simp
    rw [div_mul_eq_mul_div, one_mul, div_le_one hK]; exact this

omit hX in
lemma measurable_avg (g : ℝ → ℝ) (hg : Measurable g) (q : ℕ → ℕ) (K : ℕ) :
    Measurable (avg g q K) :=
  measurable_const.mul (Finset.measurable_sum _ (fun s _ => hg.comp (measurable_pi_apply _)))

omit hX in
/-- `|E[H D]| ≤ √(E D²)` for `|H| ≤ 1`. -/
lemma abs_integral_mul_le (H D : Ω → ℝ) (hH : Measurable H) (hD : Measurable D)
    (hH1 : ∀ ω, |H ω| ≤ 1) (C : ℝ) (hDC : ∀ ω, |D ω| ≤ C) :
    |∫ ω, H ω * D ω ∂P| ≤ Real.sqrt (∫ ω, D ω ^ 2 ∂P) := by
  apply Real.abs_le_sqrt
  have hb : ∀ ω, |H ω * D ω| ≤ C := fun ω => by
    rw [abs_mul]
    have := mul_le_mul (hH1 ω) (hDC ω) (abs_nonneg _) zero_le_one
    linarith
  calc (∫ ω, H ω * D ω ∂P) ^ 2 ≤ ∫ ω, (H ω * D ω) ^ 2 ∂P := sq_integral_le P (hH.mul hD) C hb
    _ ≤ ∫ ω, D ω ^ 2 ∂P := by
        apply integral_mono
        · exact integrable_of_abs_le P ((hH.mul hD).pow_const 2) (C ^ 2) (fun ω => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
        · exact integrable_of_abs_le P (hD.pow_const 2) (C ^ 2) (fun ω => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDC ω) 2)
        · intro ω
          simp only [mul_pow]
          have : H ω ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hH1 ω)
          nlinarith [sq_nonneg (D ω)]

omit [IsProbabilityMeasure P] in
lemma replace (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (i : ℕ) (h : (ℕ → ℝ) → ℝ) (hh : Measurable h) (n0 : ℕ)
    (hdep : ∀ y y' : ℕ → ℝ, (∀ t, t < n0 → t ≠ i → y t = y' t) → h y = h y')
    (g : ℝ → ℝ) (hg : Measurable g) (N : ℕ) :
    ∃ j, N ≤ j ∧ ∫ ω, h (fun t => X t ω) * g (X i ω) ∂P =
      ∫ ω, h (fun t => X t ω) * g (X j ω) ∂P := by
  set n := max (max N n0) (i + 1) with hn
  have hn1 : 1 ≤ n := le_trans (by omega) (le_max_right _ _)
  have hi : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
  have hn0 : n0 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨j, hj, heq⟩ := h3 n hn1 i hi
  refine ⟨j, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj, ?_⟩
  let ext : (Fin n → ℝ) → (ℕ → ℝ) := fun y t => if ht : t < n then y ⟨t, ht⟩ else 0
  have hext : Measurable ext := by
    apply measurable_pi_iff.mpr; intro t
    by_cases ht : t < n
    · simp only [ext, ht, dif_pos]; exact measurable_pi_apply _
    · simp only [ext, ht, dif_neg, not_false_eq_true]; exact measurable_const
  let Φ : (Fin n → ℝ) → ℝ := fun y => h (ext y) * g (y ⟨i, hi⟩)
  have hΦ : Measurable Φ := (hh.comp hext).mul (hg.comp (measurable_pi_apply _))
  have m1 : Measurable (fun ω (t : Fin n) => X t ω) := measurable_pi_lambda _ (fun t => hX t)
  have m2 : Measurable (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω) :=
    measurable_pi_lambda _ (fun t => hX _)
  have e1 : ∫ ω, h (fun t => X t ω) * g (X i ω) ∂P =
      ∫ y, Φ y ∂(P.map (fun ω (t : Fin n) => X t ω)) := by
    rw [integral_map m1.aemeasurable hΦ.aestronglyMeasurable]
    congr 1; funext ω
    simp only [Φ]
    congr 1
    apply hdep; intro t ht _
    have : t < n := lt_of_lt_of_le ht hn0
    simp [ext, this]
  have e2 : ∫ ω, h (fun t => X t ω) * g (X j ω) ∂P =
      ∫ y, Φ y ∂(P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω)) := by
    rw [integral_map m2.aemeasurable hΦ.aestronglyMeasurable]
    congr 1; funext ω
    simp only [Φ]
    congr 1
    · apply hdep; intro t ht hti
      have : t < n := lt_of_lt_of_le ht hn0
      simp [ext, this, hti]
  rw [e1, e2, heq]

omit [IsProbabilityMeasure P] in
lemma replace_seq (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (i : ℕ) (h : (ℕ → ℝ) → ℝ) (hh : Measurable h) (n0 : ℕ)
    (hdep : ∀ y y' : ℕ → ℝ, (∀ t, t < n0 → t ≠ i → y t = y' t) → h y = h y')
    (g : ℝ → ℝ) (hg : Measurable g) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ s, ∫ ω, h (fun t => X t ω) * g (X i ω) ∂P =
      ∫ ω, h (fun t => X t ω) * g (X (p s) ω) ∂P := by
  choose J hJ hJeq using fun N => replace P X hX h3 i h hh n0 hdep g hg N
  let p : ℕ → ℕ := fun s => Nat.rec (J 0) (fun _ ps => J (ps + 1)) s
  refine ⟨p, strictMono_nat_of_lt_succ (fun s => ?_), fun s => ?_⟩
  · show p s < J (p s + 1); exact lt_of_lt_of_le (Nat.lt_succ_self _) (hJ _)
  · cases s with
    | zero => exact hJeq 0
    | succ s => exact hJeq _

lemma step2 (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (i : ℕ) (h : (ℕ → ℝ) → ℝ) (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1) (n0 : ℕ)
    (hdep : ∀ y y' : ℕ → ℝ, (∀ t, t < n0 → t ≠ i → y t = y' t) → h y = h y')
    (q : ℕ → ℕ) (hq : Function.Injective q) (K : ℕ) (hK : 0 < K) :
    |∫ ω, h (fun t => X t ω) * g (X i ω) ∂P -
      ∫ ω, h (fun t => X t ω) * avg g q K (fun t => X t ω) ∂P| ≤ Real.sqrt (2 / K) := by
  obtain ⟨p, hp, hpe⟩ := replace_seq P X hX h3 i h hh n0 hdep g hg
  have mX : Measurable (fun ω t => X t ω) := measurable_pi_lambda _ hX
  have mH : Measurable (fun ω => h (fun t => X t ω)) := hh.comp mX
  have hI : ∀ k, Integrable (fun ω => h (fun t => X t ω) * g (X k ω)) P := fun k =>
    integrable_of_abs_le P (mH.mul (hg.comp (hX k))) 1 (fun ω => by
      rw [abs_mul]
      have := mul_le_mul (hh1 (fun t => X t ω)) (show |g (X k ω)| ≤ 1 by
        rw [abs_of_nonneg (hg0 _)]; exact hg1 _) (abs_nonneg _) zero_le_one
      linarith)
  have hIa : ∀ q' : ℕ → ℕ, Integrable (fun ω => h (fun t => X t ω) * avg g q' K (fun t => X t ω)) P :=
    fun q' => integrable_of_abs_le P (mH.mul ((measurable_avg g hg q' K).comp mX)) 1 (fun ω => by
      rw [abs_mul]
      have := mul_le_mul (hh1 (fun t => X t ω)) (show |avg g q' K (fun t => X t ω)| ≤ 1 by
        rw [abs_of_nonneg (avg_nonneg g hg0 _ _ _)]; exact avg_le_one g hg1 _ _ _)
        (abs_nonneg _) zero_le_one
      linarith)
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have eavg : ∫ ω, h (fun t => X t ω) * avg g p K (fun t => X t ω) ∂P =
      ∫ ω, h (fun t => X t ω) * g (X i ω) ∂P := by
    have : (fun ω => h (fun t => X t ω) * avg g p K (fun t => X t ω)) =
        fun ω => (1 / (K : ℝ)) * ∑ s ∈ Finset.range K, h (fun t => X t ω) * g (X (p s) ω) := by
      funext ω; simp only [avg]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [this, integral_const_mul, integral_finset_sum _ (fun s _ => hI _)]
    simp_rw [← hpe]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [← eavg, ← integral_sub (hIa p) (hIa q)]
  have hfun : (fun ω => h (fun t => X t ω) * avg g p K (fun t => X t ω) -
      h (fun t => X t ω) * avg g q K (fun t => X t ω)) =
      fun ω => h (fun t => X t ω) * (avg g p K (fun t => X t ω) - avg g q K (fun t => X t ω)) := by
    funext ω; ring
  rw [hfun]
  calc _ ≤ Real.sqrt (∫ ω, (avg g p K (fun t => X t ω) - avg g q K (fun t => X t ω)) ^ 2 ∂P) :=
        abs_integral_mul_le P _ _ mH (((measurable_avg g hg p K).comp mX).sub
          ((measurable_avg g hg q K).comp mX)) (fun ω => hh1 _) 1 (fun ω => by
          have a1 := avg_nonneg g hg0 p K (fun t => X t ω)
          have a2 := avg_le_one g hg1 p K (fun t => X t ω)
          have a3 := avg_nonneg g hg0 q K (fun t => X t ω)
          have a4 := avg_le_one g hg1 q K (fun t => X t ω)
          rw [abs_le]; constructor <;> linarith)
    _ ≤ Real.sqrt (2 / K) :=
        Real.sqrt_le_sqrt (sq_diff P X hX h1 h2 g hg hg0 hg1 p q hp.injective hq K hK)

section Tele

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit hX in
/-- the `l`-th factor of the `r`-th hybrid product: block average for the first `r` factors
(in the order `e`), the original coordinate `k l` for the others. -/
noncomputable def fac (e : ι ≃ Fin (Fintype.card ι)) (g : ι → ℝ → ℝ) (k : ι → ℕ) (base K r : ℕ)
    (l : ι) (y : ℕ → ℝ) : ℝ :=
  if ((e l : ℕ) < r) then avg (g l) (fun s => base + (e l : ℕ) * K + s) K y else g l (y (k l))

omit hX in
lemma fac_nonneg (e : ι ≃ Fin (Fintype.card ι)) (g : ι → ℝ → ℝ) (hg0 : ∀ l x, 0 ≤ g l x)
    (k : ι → ℕ) (base K r : ℕ) (l : ι) (y : ℕ → ℝ) : 0 ≤ fac e g k base K r l y := by
  unfold fac; split_ifs
  · exact avg_nonneg _ (hg0 l) _ _ _
  · exact hg0 _ _

omit hX in
lemma fac_le_one (e : ι ≃ Fin (Fintype.card ι)) (g : ι → ℝ → ℝ) (hg1 : ∀ l x, g l x ≤ 1)
    (k : ι → ℕ) (base K r : ℕ) (l : ι) (y : ℕ → ℝ) : fac e g k base K r l y ≤ 1 := by
  unfold fac; split_ifs
  · exact avg_le_one _ (hg1 l) _ _ _
  · exact hg1 _ _

omit hX in
lemma measurable_fac (e : ι ≃ Fin (Fintype.card ι)) (g : ι → ℝ → ℝ) (hg : ∀ l, Measurable (g l))
    (k : ι → ℕ) (base K r : ℕ) (l : ι) : Measurable (fac e g k base K r l) := by
  unfold fac; split_ifs
  · exact measurable_avg _ (hg l) _ _
  · exact (hg l).comp (measurable_pi_apply _)

lemma tele_step (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (e : ι ≃ Fin (Fintype.card ι)) (g : ι → ℝ → ℝ) (hg : ∀ l, Measurable (g l))
    (hg0 : ∀ l x, 0 ≤ g l x) (hg1 : ∀ l x, g l x ≤ 1)
    (k : ι → ℕ) (hk : Function.Injective k) (base : ℕ) (hbase : ∀ l, k l < base)
    (K : ℕ) (hK : 0 < K) (r : ℕ) (hr : r < Fintype.card ι) :
    |∫ ω, ∏ l, fac e g k base K r l (fun t => X t ω) ∂P -
      ∫ ω, ∏ l, fac e g k base K (r + 1) l (fun t => X t ω) ∂P| ≤ Real.sqrt (2 / K) := by
  set l0 := e.symm ⟨r, hr⟩ with hl0
  have he0 : (e l0 : ℕ) = r := by simp [hl0]
  have hne : ∀ l, l ≠ l0 → (e l : ℕ) ≠ r := by
    intro l hl h; apply hl; apply e.injective; ext; rw [h, he0]
  let h : (ℕ → ℝ) → ℝ := fun y => ∏ l ∈ Finset.univ.erase l0, fac e g k base K r l y
  have hsame : ∀ l ∈ Finset.univ.erase l0, ∀ y,
      fac e g k base K (r + 1) l y = fac e g k base K r l y := by
    intro l hl y
    have h' := hne l (Finset.ne_of_mem_erase hl)
    unfold fac
    have : ((e l : ℕ) < r + 1) ↔ ((e l : ℕ) < r) := by omega
    simp only [this]
  have hA : ∀ y, ∏ l, fac e g k base K r l y = h y * g l0 (y (k l0)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0), mul_comm]
    congr 1
    unfold fac; rw [if_neg (by omega)]
  have hB : ∀ y, ∏ l, fac e g k base K (r + 1) l y =
      h y * avg (g l0) (fun s => base + (e l0 : ℕ) * K + s) K y := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl (fun l hl => hsame l hl y)
    · unfold fac; rw [if_pos (by omega)]
  simp_rw [hA, hB]
  have hh : Measurable h := Finset.measurable_prod _ (fun l _ => measurable_fac e g hg k base K r l)
  have hh1 : ∀ y, |h y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (Finset.prod_nonneg (fun l _ => fac_nonneg e g hg0 k base K r l y))]
    exact Finset.prod_le_one (fun l _ => fac_nonneg e g hg0 k base K r l y)
      (fun l _ => fac_le_one e g hg1 k base K r l y)
  refine step2 P X hX h1 h2 h3 (g l0) (hg l0) (hg0 l0) (hg1 l0) (k l0) h hh hh1
    (base + Fintype.card ι * K) ?_ _ ?_ K hK
  · intro y y' hyy
    refine Finset.prod_congr rfl (fun l hl => ?_)
    have hl' := Finset.ne_of_mem_erase hl
    have hel : (e l : ℕ) < Fintype.card ι := (e l).isLt
    unfold fac
    split_ifs
    · unfold avg; congr 1
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hs' := Finset.mem_range.mp hs
      congr 1
      apply hyy <;> beta_reduce
      · have : (e l : ℕ) * K + s < Fintype.card ι * K := by
          calc (e l : ℕ) * K + s < (e l : ℕ) * K + K := by omega
            _ = ((e l : ℕ) + 1) * K := by ring
            _ ≤ Fintype.card ι * K := Nat.mul_le_mul_right _ hel
        omega
      · have := hbase l0; omega
    · congr 1
      apply hyy
      · have := hbase l; have : 0 ≤ Fintype.card ι * K := Nat.zero_le _; omega
      · exact fun heq => hl' (hk heq)
  · intro a b hab; simpa using hab

lemma tele (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (e : ι ≃ Fin (Fintype.card ι)) (g : ι → ℝ → ℝ) (hg : ∀ l, Measurable (g l))
    (hg0 : ∀ l x, 0 ≤ g l x) (hg1 : ∀ l x, g l x ≤ 1)
    (k : ι → ℕ) (hk : Function.Injective k) (base : ℕ) (hbase : ∀ l, k l < base)
    (K : ℕ) (hK : 0 < K) :
    |∫ ω, ∏ l, g l (X (k l) ω) ∂P -
      ∫ ω, ∏ l, avg (g l) (fun s => base + (e l : ℕ) * K + s) K (fun t => X t ω) ∂P| ≤
      Fintype.card ι * Real.sqrt (2 / K) := by
  have h0 : ∀ ω, ∏ l, g l (X (k l) ω) = ∏ l, fac e g k base K 0 l (fun t => X t ω) := by
    intro ω; refine Finset.prod_congr rfl (fun l _ => ?_); unfold fac; simp
  have hc : ∀ ω, ∏ l, avg (g l) (fun s => base + (e l : ℕ) * K + s) K (fun t => X t ω) =
      ∏ l, fac e g k base K (Fintype.card ι) l (fun t => X t ω) := by
    intro ω; refine Finset.prod_congr rfl (fun l _ => ?_); unfold fac; rw [if_pos (e l).isLt]
  simp_rw [h0, hc]
  have key : ∀ r, r ≤ Fintype.card ι →
      |∫ ω, ∏ l, fac e g k base K 0 l (fun t => X t ω) ∂P -
        ∫ ω, ∏ l, fac e g k base K r l (fun t => X t ω) ∂P| ≤ r * Real.sqrt (2 / K) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have := tele_step P X hX h1 h2 h3 e g hg hg0 hg1 k hk base hbase K hK r (by omega)
      have := ih (by omega)
      calc _ ≤ |∫ ω, ∏ l, fac e g k base K 0 l (fun t => X t ω) ∂P -
            ∫ ω, ∏ l, fac e g k base K r l (fun t => X t ω) ∂P| +
            |∫ ω, ∏ l, fac e g k base K r l (fun t => X t ω) ∂P -
            ∫ ω, ∏ l, fac e g k base K (r + 1) l (fun t => X t ω) ∂P| := abs_sub_le _ _ _
        _ ≤ r * Real.sqrt (2 / K) + Real.sqrt (2 / K) := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * Real.sqrt (2 / K) := by push_cast; ring
  exact key _ le_rfl

end Tele

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma prod_eq (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (g : ι → ℝ → ℝ) (hg : ∀ l, Measurable (g l))
    (hg0 : ∀ l x, 0 ≤ g l x) (hg1 : ∀ l x, g l x ≤ 1)
    (k k' : ι → ℕ) (hk : Function.Injective k) (hk' : Function.Injective k') :
    ∫ ω, ∏ l, g l (X (k l) ω) ∂P = ∫ ω, ∏ l, g l (X (k' l) ω) ∂P := by
  set e := Fintype.equivFin ι
  set base := Finset.univ.sup k + Finset.univ.sup k' + 1
  have hb : ∀ l, k l < base := fun l => by
    have := Finset.le_sup (f := k) (Finset.mem_univ l); omega
  have hb' : ∀ l, k' l < base := fun l => by
    have := Finset.le_sup (f := k') (Finset.mem_univ l); omega
  set A := ∫ ω, ∏ l, g l (X (k l) ω) ∂P
  set B := ∫ ω, ∏ l, g l (X (k' l) ω) ∂P
  have hbound : ∀ K : ℕ, 0 < K → |A - B| ≤ 2 * Fintype.card ι * Real.sqrt (2 / K) := by
    intro K hK
    have t1 := tele P X hX h1 h2 h3 e g hg hg0 hg1 k hk base hb K hK
    have t2 := tele P X hX h1 h2 h3 e g hg hg0 hg1 k' hk' base hb' K hK
    rw [abs_sub_comm] at t2
    calc |A - B| ≤ _ + _ := abs_sub_le A _ B
      _ ≤ _ := by linarith
  have ht : Filter.Tendsto (fun K : ℕ => 2 * (Fintype.card ι : ℝ) * Real.sqrt (2 / K))
      Filter.atTop (nhds 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).const_mul (2 * (Fintype.card ι : ℝ))
    simpa using this
  have : |A - B| ≤ 0 := ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, fun K hK => hbound K hK⟩)
  have := abs_nonneg (A - B)
  have : A - B = 0 := abs_eq_zero.mp (le_antisymm (by assumption) this)
  linarith

lemma law_eq (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω))
    (k k' : ι → ℕ) (hk : Function.Injective k) (hk' : Function.Injective k') :
    P.map (fun ω (l : ι) => X (k l) ω) = P.map (fun ω (l : ι) => X (k' l) ω) := by
  have mk : Measurable (fun ω (l : ι) => X (k l) ω) := measurable_pi_lambda _ (fun l => hX _)
  have mk' : Measurable (fun ω (l : ι) => X (k' l) ω) := measurable_pi_lambda _ (fun l => hX _)
  haveI := Measure.isProbabilityMeasure_map (μ := P) mk.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := P) mk'.aemeasurable
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi (fun S hS => ?_) (by simp)
  obtain ⟨A, hA, rfl⟩ := hS
  have hA' : ∀ l, MeasurableSet (A l) := fun l => hA l (Set.mem_univ l)
  rw [Measure.map_apply mk (MeasurableSet.univ_pi hA'), Measure.map_apply mk' (MeasurableSet.univ_pi hA')]
  have key : ∀ kk : ι → ℕ, Function.Injective kk →
      P.real ((fun ω (l : ι) => X (kk l) ω) ⁻¹' Set.univ.pi A) =
        ∫ ω, ∏ l, (A l).indicator (fun _ => (1 : ℝ)) (X (kk l) ω) ∂P := by
    intro kk _
    have hS : MeasurableSet ((fun ω (l : ι) => X (kk l) ω) ⁻¹' Set.univ.pi A) :=
      (measurable_pi_lambda _ (fun l => hX _)) (MeasurableSet.univ_pi hA')
    rw [← integral_indicator_one hS]
    congr 1; funext ω
    by_cases h : ∀ l, X (kk l) ω ∈ A l
    · have hm : ω ∈ (fun ω (l : ι) => X (kk l) ω) ⁻¹' Set.univ.pi A := by simpa using h
      rw [Set.indicator_of_mem hm]
      symm; exact Finset.prod_eq_one (fun l _ => Set.indicator_of_mem (h l) _)
    · push Not at h
      obtain ⟨l, hl⟩ := h
      have hm : ω ∉ (fun ω (l : ι) => X (kk l) ω) ⁻¹' Set.univ.pi A := by
        simp only [Set.mem_preimage, Set.mem_univ_pi, not_forall]; exact ⟨l, hl⟩
      rw [Set.indicator_of_notMem hm]
      symm; exact Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl _)
  have hreal : P.real ((fun ω (l : ι) => X (k l) ω) ⁻¹' Set.univ.pi A) =
      P.real ((fun ω (l : ι) => X (k' l) ω) ⁻¹' Set.univ.pi A) := by
    rw [key k hk, key k' hk']
    exact prod_eq P X hX h1 h2 h3 (fun l => (A l).indicator (fun _ => (1 : ℝ)))
      (fun l => measurable_const.indicator (hA' l))
      (fun l x => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (fun l x => by unfold Set.indicator; split_ifs <;> norm_num) k k' hk hk'
  simpa [Measure.real, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    using hreal

end Main

end PhyloCSP.T81Aux

open PhyloCSP.T81Aux in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h1 : ∀ i j, P.map (X i) = P.map (X j))
    (h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (X i ω, X j ω)) = P.map (fun ω => (X i' ω, X j' ω)))
    (h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => X t ω) =
        P.map (fun ω (t : Fin n) => X (if (t : ℕ) = i then j else t) ω)) :
    ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite →
      P.map (fun ω i => X (σ i) ω) = P.map (fun ω i => X i ω) := by
  intro σ _
  have m1 : Measurable (fun ω i => X (σ i) ω) := measurable_pi_lambda _ (fun i => hX _)
  have m2 : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ (fun i => hX _)
  haveI := Measure.isProbabilityMeasure_map (μ := P) m1.aemeasurable
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun t ht => ?_) (by
      haveI := Measure.isProbabilityMeasure_map (μ := P) m2.aemeasurable; simp)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 ht
  rw [Measure.map_apply m1 (hS.cylinder), Measure.map_apply m2 (hS.cylinder)]
  have e1 : (fun ω i => X (σ i) ω) ⁻¹' cylinder s S = (fun ω (l : ↥s) => X (σ l) ω) ⁻¹' S := rfl
  have e2 : (fun ω i => X i ω) ⁻¹' cylinder s S = (fun ω (l : ↥s) => X l ω) ⁻¹' S := rfl
  rw [e1, e2, ← Measure.map_apply (measurable_pi_lambda _ (fun l => hX _)) hS,
    ← Measure.map_apply (measurable_pi_lambda _ (fun l => hX _)) hS]
  classical
  rw [law_eq P X hX h1 h2 h3 (fun l : ↥s => σ l) (fun l : ↥s => (l : ℕ))
    (σ.injective.comp Subtype.val_injective) Subtype.val_injective]
