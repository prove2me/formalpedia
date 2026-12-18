-- Prove2me | solution 1 for GeneralQPA.lemma_S4_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:12:33.099488+00:00
-- url     : https://prove2.me/submissions/61678bea-13c8-419a-8c07-63c258d469cf

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux
import Theorems.hex_f8.hex_12.Thm_GeneralQPA_lemma_S4_21

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace S422

lemma rising_succ (x : ℝ) (n : ℕ) : rising x (n + 1) = rising x n * (x + n) := by
  unfold rising; rw [ascPochhammer_succ_eval]

lemma rising_zero (x : ℝ) : rising x 0 = 1 := by unfold rising; simp

lemma rising_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  induction n with
  | zero => rw [rising_zero]; exact one_pos
  | succ n ih => rw [rising_succ]; exact mul_pos ih (by positivity)

lemma fact_rising (n k : ℕ) : (Nat.factorial n : ℝ) * rising ((n : ℝ) + 1) k = (Nat.factorial (n + k) : ℝ) := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih =>
    rw [rising_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
    push_cast; ring

lemma rising_abs_le (t m : ℕ) : |rising (-(t : ℝ)) m| ≤ rising ((t : ℝ) + 1) m := by
  induction m with
  | zero => simp [rising_zero]
  | succ m ih =>
    rw [rising_succ, rising_succ, abs_mul]
    apply mul_le_mul ih _ (abs_nonneg _) (le_of_lt (rising_pos _ (by positivity) _))
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma rising_abs_ge (x : ℝ) (m : ℕ) (hx : x ≤ -(m : ℝ)) : (Nat.factorial m : ℝ) ≤ |rising x m| := by
  have key : ∀ j, j ≤ m → (∏ r ∈ range j, ((m : ℝ) - r)) ≤ |rising x j| := by
    intro j
    induction j with
    | zero => intro _; simp [rising_zero]
    | succ j ih =>
      intro hj
      rw [prod_range_succ, rising_succ, abs_mul]
      have h1 : (0 : ℝ) ≤ ∏ r ∈ range j, ((m : ℝ) - r) := by
        apply prod_nonneg; intro r hr; rw [mem_range] at hr
        have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
        linarith
      have h2 : (m : ℝ) - j ≤ |x + j| := by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        rw [abs_of_neg (by linarith)]; linarith
      have h3 : (0 : ℝ) ≤ (m : ℝ) - j := by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        linarith
      exact mul_le_mul (ih (by omega)) h2 h3 (abs_nonneg _)
  have e : (∏ r ∈ range m, ((m : ℝ) - r)) = (Nat.factorial m : ℝ) := by
    rw [← Finset.prod_range_reflect]
    have : ∀ r ∈ range m, ((m : ℝ) - ((m - 1 - r : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
      intro r hr; rw [mem_range] at hr
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [prod_congr rfl this, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [← e]; exact key m le_rfl

lemma gEnt_scale (n : ℝ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    gEnt (n * x) = n * gEnt x + n * x * Real.log n := by
  unfold gEnt
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_mul hn.ne' h.ne']; ring

lemma gEnt_shift (y t : ℝ) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    gEnt (y + t) ≤ gEnt y + t + t * Real.log (y + t + 1) := by
  unfold gEnt
  rcases ht.eq_or_lt with h0 | htp
  · subst h0; simp
  have hyt : 0 < y + t := by linarith
  have hlog1 : Real.log (y + t) ≤ Real.log (y + t + 1) := Real.log_le_log hyt (by linarith)
  rcases hy.eq_or_lt with hy0 | hyp
  · subst hy0
    simp only [zero_add, zero_mul] at hlog1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hlog1 htp.le]
  · have h1 : Real.log (y + t) - Real.log y ≤ t / y := by
      rw [← Real.log_div hyt.ne' hyp.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hyt hyp)
      have e : (y + t) / y - 1 = t / y := by field_simp; ring
      linarith
    have h2 : y * (Real.log (y + t) - Real.log y) ≤ t := by
      have := mul_le_mul_of_nonneg_left h1 hyp.le
      rwa [mul_div_cancel₀ _ hyp.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left hlog1 htp.le]

lemma log_div_tendsto (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => y n / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (y n + 1) / n) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, y n / n < |L| + 1 :=
    hL (Iio_mem_nhds (by linarith [le_abs_self L]))
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using this
  set C : ℝ := |L| + 2 with hC
  have hC1 : 1 < C := by rw [hC]; linarith [abs_nonneg L]
  have hup : Tendsto (fun n : ℕ => (Real.log C + Real.log n) / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log C / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      hlog.comp tendsto_natCast_atTop_atTop
    have := h1.add h2
    simp only [add_zero] at this
    refine this.congr (fun n => ?_)
    simp only [Function.comp, add_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_nonneg (Real.log_nonneg (by linarith [hy n])) hn0.le
  · filter_upwards [hev, eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : y n < (|L| + 1) * n := by rwa [div_lt_iff₀ hn0] at h
    have h2 : y n + 1 ≤ C * n := by
      rw [hC]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    apply div_le_div_of_nonneg_right _ hn0.le
    rw [← Real.log_mul (by linarith) hn0.ne']
    exact Real.log_le_log (by linarith [hy n]) h2

end S422

namespace S422

variable {d : ℕ}

/-- the shifted gap below `k`, as a natural number -/
def Dn (ς : YD d) (k ℓ : Fin d) : ℕ := (shiftedGap ς k ℓ).toNat

/-- the positive upper bound -/
noncomputable def Ub (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : ℝ :=
  (Nat.multinomial univ mv : ℝ) * (∏ ℓ ∈ univ.filter (· < k), (2 : ℝ) ^ (tt ℓ.val + mv ℓ)) *
    ∏ ℓ ∈ univ.filter (k < ·), ((Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ)))

lemma Ub_pos (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : 0 < Ub ς k mv tt := by
  unfold Ub
  apply mul_pos (mul_pos _ (prod_pos (fun _ _ => by positivity))) (prod_pos (fun _ _ => by positivity))
  exact_mod_cast Nat.multinomial_pos _ _

lemma num_le_Ub (n : ℕ) (ς : YD d) (hς : ς ∈ partitionsOf d n) (k : Fin d) (mv : Fin d → ℕ)
    (hmv : ∀ (i : Fin d) (h : i.val + 1 < d), (mv i : ℤ) ≤ ς i - ς (nextRow i h)) (tt : ℕ → ℕ) :
    intensiveNumerator ς k mv tt ≤ Ub ς k mv tt := by
  have hanti : Antitone ς := (Finset.mem_filter.mp hς).2.1
  unfold intensiveNumerator Ub
  set A := ∏ ℓ ∈ univ.filter (· < k),
      rising (-(tt ℓ.val : ℝ)) (mv ℓ) / rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ) with hA
  set B := ∏ ℓ ∈ univ.filter (k < ·),
      rising ((tt (ℓ.val - 1) : ℝ) + 1) (mv ℓ) / rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ) with hB
  have hBeq : B = ∏ ℓ ∈ univ.filter (k < ·), ((Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ))) := by
    rw [hB]
    apply prod_congr rfl
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    have hnn : 0 ≤ shiftedGap ς k ℓ := by
      unfold shiftedGap
      have := hanti hℓ.le
      simp only [Fin.lt_iff_val_lt_val] at hℓ
      omega
    have hD : ((shiftedGap ς k ℓ : ℤ) : ℝ) = ((Dn ς k ℓ : ℕ) : ℝ) := by
      unfold Dn
      have : ((shiftedGap ς k ℓ).toNat : ℤ) = shiftedGap ς k ℓ := Int.toNat_of_nonneg hnn
      rw [← this]; push_cast; rfl
    rw [hD]
    have h1 := fact_rising (tt (ℓ.val - 1)) (mv ℓ)
    have h2 := fact_rising (Dn ς k ℓ) (mv ℓ)
    have hf1 : (0 : ℝ) < Nat.factorial (tt (ℓ.val - 1)) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < Nat.factorial (Dn ς k ℓ) := by exact_mod_cast Nat.factorial_pos _
    have hf3 : (0 : ℝ) < Nat.factorial (Dn ς k ℓ + mv ℓ) := by exact_mod_cast Nat.factorial_pos _
    rw [← h1, ← h2]
    have hr1 := rising_pos ((Dn ς k ℓ : ℝ) + 1) (by positivity) (mv ℓ)
    field_simp
  have hB0 : 0 ≤ B := by rw [hBeq]; exact prod_nonneg (fun _ _ => by positivity)
  have hAabs : |A| ≤ ∏ ℓ ∈ univ.filter (· < k), (2 : ℝ) ^ (tt ℓ.val + mv ℓ) := by
    rw [hA, Finset.abs_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro ℓ hℓ
    simp only [mem_filter, mem_univ, true_and] at hℓ
    have hl1 : ℓ.val + 1 < d := by have := k.isLt; simp only [Fin.lt_iff_val_lt_val] at hℓ; omega
    have hm := hmv ℓ hl1
    have h2 : ς k ≤ ς (nextRow ℓ hl1) := hanti (by
      simp only [nextRow, Fin.le_iff_val_le_val]; simp only [Fin.lt_iff_val_lt_val] at hℓ; omega)
    have hx : ((shiftedGap ς k ℓ : ℤ) : ℝ) + 1 ≤ -((mv ℓ : ℕ) : ℝ) := by
      have : shiftedGap ς k ℓ + 1 ≤ -((mv ℓ : ℕ) : ℤ) := by
        unfold shiftedGap; simp only [Fin.lt_iff_val_lt_val] at hℓ; omega
      exact_mod_cast this
    have hge := rising_abs_ge _ (mv ℓ) hx
    have hfp : (0 : ℝ) < Nat.factorial (mv ℓ) := by exact_mod_cast Nat.factorial_pos _
    rw [abs_div]
    calc |rising (-(tt ℓ.val : ℝ)) (mv ℓ)| / |rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ)|
        ≤ rising ((tt ℓ.val : ℝ) + 1) (mv ℓ) / (Nat.factorial (mv ℓ) : ℝ) :=
          div_le_div₀ (le_of_lt (rising_pos _ (by positivity) _)) (rising_abs_le _ _) hfp hge
      _ = ((tt ℓ.val + mv ℓ).choose (mv ℓ) : ℝ) := by
          have h1 := fact_rising (tt ℓ.val) (mv ℓ)
          have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (mv ℓ) (tt ℓ.val))
          rw [show tt ℓ.val + mv ℓ - mv ℓ = tt ℓ.val by omega] at hc
          have hc' : ((tt ℓ.val + mv ℓ).choose (mv ℓ) : ℝ) * (Nat.factorial (mv ℓ) : ℝ) *
              (Nat.factorial (tt ℓ.val) : ℝ) = (Nat.factorial (tt ℓ.val + mv ℓ) : ℝ) := by
            exact_mod_cast hc
          have hft : (0 : ℝ) < Nat.factorial (tt ℓ.val) := by exact_mod_cast Nat.factorial_pos _
          rw [div_eq_iff hfp.ne']
          apply mul_left_cancel₀ hft.ne'
          rw [h1, ← hc']; ring
      _ ≤ (2 : ℝ) ^ (tt ℓ.val + mv ℓ) := by exact_mod_cast Nat.choose_le_two_pow _ _
  have hmult : (0 : ℝ) ≤ (Nat.multinomial univ mv : ℝ) := Nat.cast_nonneg _
  calc (Nat.multinomial univ mv : ℝ) * A * B ≤ (Nat.multinomial univ mv : ℝ) * |A| * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        exact mul_le_mul_of_nonneg_left (le_abs_self A) hmult
    _ ≤ (Nat.multinomial univ mv : ℝ) * (∏ ℓ ∈ univ.filter (· < k), (2 : ℝ) ^ (tt ℓ.val + mv ℓ)) * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        exact mul_le_mul_of_nonneg_left hAabs hmult
    _ = _ := by rw [hBeq]

end S422

namespace S422

variable {d : ℕ}

lemma scale_nat (n : ℝ) (hn : 0 < n) (y : ℝ) (hy : 0 ≤ y) :
    gEnt y = n * gEnt (y / n) + y * Real.log n := by
  have := gEnt_scale n hn (y / n) (div_nonneg hy hn.le)
  rw [mul_div_cancel₀ _ hn.ne'] at this
  rw [this]

section
variable (K : ℝ) (hK : ∀ y : ℕ, |Real.log (Nat.factorial y : ℝ) - (gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1))
include hK

lemma stir_up (y : ℕ) : Real.log (Nat.factorial y : ℝ) ≤ gEnt y - y + K * Real.log ((y : ℝ) + 1) := by
  have := hK y; rw [abs_le] at this; linarith [this.2]

lemma stir_lo (y : ℕ) : gEnt y - y - K * Real.log ((y : ℝ) + 1) ≤ Real.log (Nat.factorial y : ℝ) := by
  have := hK y; rw [abs_le] at this; linarith [this.1]

lemma T3_term (n : ℝ) (hn : 0 < n) (t m D : ℕ) :
    Real.log (Nat.factorial (t + m) : ℝ) - Real.log (Nat.factorial t : ℝ) +
        Real.log (Nat.factorial D : ℝ) - Real.log (Nat.factorial (D + m) : ℝ) ≤
      n * (gEnt ((m : ℝ) / n) + gEnt ((D : ℝ) / n) - gEnt (((D : ℝ) + m) / n)) +
        K * (Real.log ((t : ℝ) + m + 1) + Real.log ((D : ℝ) + 1) + Real.log ((D : ℝ) + m + 1)) +
        t * Real.log ((m : ℝ) + t + 1) := by
  have h1 := stir_up K hK (t + m)
  have h2 : 0 ≤ Real.log (Nat.factorial t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero t))
  have h3 := stir_up K hK D
  have h4 := stir_lo K hK (D + m)
  have hsh := gEnt_shift (m : ℝ) (t : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e1 := scale_nat n hn (m : ℝ) (Nat.cast_nonneg _)
  have e2 := scale_nat n hn (D : ℝ) (Nat.cast_nonneg _)
  have e3 := scale_nat n hn ((D : ℝ) + m) (by positivity)
  push_cast at h1 h4
  have e4 : ((t : ℝ) + m) = (m : ℝ) + t := by ring
  rw [e4] at h1
  have e5 : (m : ℝ) + t + 1 = (t : ℝ) + m + 1 := by ring
  rw [e5] at hsh ⊢
  have e6 : ((D : ℝ) + m) / n = (D : ℝ) / n + (m : ℝ) / n := by ring
  rw [show (m : ℝ) + t + 1 = (t : ℝ) + m + 1 by ring] at h1
  nlinarith [e1, e2, e3]

lemma T1_bound (n : ℝ) (hn : 0 < n) (mv : Fin d → ℕ) :
    Real.log (Nat.multinomial univ mv : ℝ) ≤
      n * (gEnt ((∑ ℓ, (mv ℓ : ℝ)) / n) - ∑ ℓ, gEnt ((mv ℓ : ℝ) / n)) +
        K * (Real.log ((∑ ℓ, (mv ℓ : ℝ)) + 1) + ∑ ℓ, Real.log ((mv ℓ : ℝ) + 1)) := by
  have hspec := Nat.multinomial_spec univ mv
  have hspecR : (∏ i, (Nat.factorial (mv i) : ℝ)) * (Nat.multinomial univ mv : ℝ) =
      (Nat.factorial (∑ i, mv i) : ℝ) := by exact_mod_cast hspec
  have hpos : ∀ i, (0 : ℝ) < Nat.factorial (mv i) := fun i => by exact_mod_cast Nat.factorial_pos _
  have hmpos : (0 : ℝ) < Nat.multinomial univ mv := by exact_mod_cast Nat.multinomial_pos _ _
  have hlog : ∑ i, Real.log (Nat.factorial (mv i) : ℝ) + Real.log (Nat.multinomial univ mv : ℝ) =
      Real.log (Nat.factorial (∑ i, mv i) : ℝ) := by
    rw [← hspecR, Real.log_mul (prod_pos (fun i _ => hpos i)).ne' hmpos.ne',
      Real.log_prod (fun i _ => (hpos i).ne')]
  have hM := stir_up K hK (∑ i, mv i)
  have hmi : ∀ i, gEnt (mv i : ℝ) - mv i - K * Real.log ((mv i : ℝ) + 1) ≤
      Real.log (Nat.factorial (mv i) : ℝ) := fun i => stir_lo K hK (mv i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ univ) => hmi i)
  push_cast at hM
  have eM := scale_nat n hn (∑ ℓ, (mv ℓ : ℝ)) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have ei : ∀ i, gEnt (mv i : ℝ) = n * gEnt ((mv i : ℝ) / n) + (mv i : ℝ) * Real.log n :=
    fun i => scale_nat n hn (mv i : ℝ) (Nat.cast_nonneg _)
  simp only [ei, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  rw [Finset.mul_sum] at *
  have : Real.log (Nat.multinomial univ mv : ℝ) = Real.log (Nat.factorial (∑ i, mv i) : ℝ) -
      ∑ i, Real.log (Nat.factorial (mv i) : ℝ) := by linarith
  rw [this]
  rw [mul_sub, mul_add, Finset.mul_sum]
  nlinarith [hsum, hM, eM]

end

end S422

namespace S422

variable {d : ℕ}

noncomputable def Fx (n : ℕ) (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) : ℝ :=
  (gEnt ((∑ ℓ, (mv ℓ : ℝ)) / n) - ∑ ℓ, gEnt ((mv ℓ : ℝ) / n)) +
    ∑ ℓ ∈ univ.filter (k < ·), (gEnt ((mv ℓ : ℝ) / n) + gEnt ((Dn ς k ℓ : ℝ) / n) -
      gEnt (((Dn ς k ℓ : ℝ) + mv ℓ) / n))

noncomputable def Ex (K : ℝ) (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : ℝ :=
  K * (Real.log ((∑ ℓ, (mv ℓ : ℝ)) + 1) + ∑ ℓ, Real.log ((mv ℓ : ℝ) + 1)) +
    ∑ ℓ ∈ univ.filter (· < k), (((tt ℓ.val : ℝ) + mv ℓ) * Real.log 2) +
    ∑ ℓ ∈ univ.filter (k < ·), (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv ℓ + 1) +
      Real.log ((Dn ς k ℓ : ℝ) + 1) + Real.log ((Dn ς k ℓ : ℝ) + mv ℓ + 1)) +
      (tt (ℓ.val - 1) : ℝ) * Real.log ((mv ℓ : ℝ) + tt (ℓ.val - 1) + 1))

lemma logUb_le (K : ℝ)
    (hK : ∀ y : ℕ, |Real.log (Nat.factorial y : ℝ) - (gEnt y - y)| ≤ K * Real.log ((y : ℝ) + 1))
    (n : ℕ) (hn : 1 ≤ n) (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) :
    Real.log (Ub ς k mv tt) ≤ n * Fx n ς k mv + Ex K ς k mv tt := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < Nat.multinomial univ mv := by exact_mod_cast Nat.multinomial_pos _ _
  have hP1 : ∀ ℓ ∈ univ.filter (· < k), (0 : ℝ) < (2 : ℝ) ^ (tt ℓ.val + mv ℓ) := fun _ _ => by positivity
  have hP2 : ∀ ℓ ∈ univ.filter (k < ·), (0 : ℝ) < (Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ)) := fun _ _ => by positivity
  unfold Ub
  rw [Real.log_mul (mul_pos hmpos (prod_pos hP1)).ne' (prod_pos hP2).ne',
    Real.log_mul hmpos.ne' (prod_pos hP1).ne', Real.log_prod (fun ℓ h => (hP1 ℓ h).ne'),
    Real.log_prod (fun ℓ h => (hP2 ℓ h).ne')]
  have h1 := T1_bound K hK (n : ℝ) hn0 mv
  have h2 : ∀ ℓ ∈ univ.filter (· < k), Real.log ((2 : ℝ) ^ (tt ℓ.val + mv ℓ)) =
      ((tt ℓ.val : ℝ) + mv ℓ) * Real.log 2 := by
    intro ℓ _; rw [Real.log_pow]; push_cast; ring
  have h3 : ∀ ℓ ∈ univ.filter (k < ·), Real.log ((Nat.factorial (tt (ℓ.val - 1) + mv ℓ) : ℝ) /
      (Nat.factorial (tt (ℓ.val - 1)) : ℝ) *
      ((Nat.factorial (Dn ς k ℓ) : ℝ) / (Nat.factorial (Dn ς k ℓ + mv ℓ) : ℝ))) ≤
      n * (gEnt ((mv ℓ : ℝ) / n) + gEnt ((Dn ς k ℓ : ℝ) / n) - gEnt (((Dn ς k ℓ : ℝ) + mv ℓ) / n)) +
      (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv ℓ + 1) +
        Real.log ((Dn ς k ℓ : ℝ) + 1) + Real.log ((Dn ς k ℓ : ℝ) + mv ℓ + 1)) +
        (tt (ℓ.val - 1) : ℝ) * Real.log ((mv ℓ : ℝ) + tt (ℓ.val - 1) + 1)) := by
    intro ℓ _
    have hf : ∀ y : ℕ, (0 : ℝ) < Nat.factorial y := fun y => by exact_mod_cast Nat.factorial_pos _
    rw [Real.log_mul (div_pos (hf _) (hf _)).ne' (div_pos (hf _) (hf _)).ne',
      Real.log_div (hf _).ne' (hf _).ne', Real.log_div (hf _).ne' (hf _).ne']
    have := T3_term K hK (n : ℝ) hn0 (tt (ℓ.val - 1)) (mv ℓ) (Dn ς k ℓ)
    linarith
  rw [sum_congr rfl h2]
  have h3' := sum_le_sum h3
  rw [sum_add_distrib, ← mul_sum] at h3'
  unfold Fx Ex
  rw [mul_add]
  linarith

end S422

open S422 in
theorem solution {d : ℕ} (k : Fin d) (Rinf δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ Rinf ℓ)
    (hRk : ∀ ℓ, ℓ < k → Rinf ℓ = 0) (hδ : ∀ ℓ, k < ℓ → 0 < δ ℓ)
    (ς : ℕ → YD d) (hς : ∀ n, ς n ∈ partitionsOf d n) (mv : ℕ → Fin d → ℕ)
    (hmv : ∀ n (i : Fin d) (h : i.val + 1 < d), (mv n i : ℤ) ≤ ς n i - ς n (nextRow i h))
    (hmlim : ∀ ℓ, Tendsto (fun n : ℕ => (mv n ℓ : ℝ) / n) atTop (𝓝 (Rinf ℓ)))
    (hΔlim : ∀ ℓ, k < ℓ → Tendsto (fun n : ℕ => ((ς n k - ς n ℓ : ℤ) : ℝ) / n) atTop (𝓝 (δ ℓ)))
    (tt : ℕ → ℕ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      intensiveNumerator (ς n) k (mv n) tt ≤
        Real.exp ((n : ℝ) * phiRate k Rinf δ + (n : ℝ) * η n) := by
  obtain ⟨K, hK⟩ := lemma_S4_21
  set Φ := phiRate k Rinf δ with hΦ
  refine ⟨fun n => (Fx n (ς n) k (mv n) - Φ) + Ex K (ς n) k (mv n) tt / n, ?_, ?_⟩
  · -- convergence
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have hconst : ∀ c : ℝ, Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
      fun c => tendsto_const_div_atTop_nhds_zero_nat c
    have hg : Continuous gEnt := by
      have : gEnt = fun x => x * Real.log x := by funext x; rfl
      rw [this]; exact Real.continuous_mul_log
    -- D / n → δ for rows below k
    have hDn : ∀ n : ℕ, ∀ ℓ : Fin d, k < ℓ → ((Dn (ς n) k ℓ : ℕ) : ℝ) =
        ((ς n k - ς n ℓ : ℤ) : ℝ) + (((ℓ : ℕ) : ℝ) - ((k : ℕ) : ℝ)) := by
      intro n ℓ hℓ
      have hanti : Antitone (ς n) := (Finset.mem_filter.mp (hς n)).2.1
      have hnn : 0 ≤ shiftedGap (ς n) k ℓ := by
        unfold shiftedGap
        have := hanti hℓ.le
        simp only [Fin.lt_iff_val_lt_val] at hℓ
        omega
      unfold Dn
      have : ((shiftedGap (ς n) k ℓ).toNat : ℤ) = shiftedGap (ς n) k ℓ := Int.toNat_of_nonneg hnn
      have h2 : (((shiftedGap (ς n) k ℓ).toNat : ℕ) : ℝ) = (((shiftedGap (ς n) k ℓ).toNat : ℤ) : ℝ) := by
        push_cast; rfl
      rw [h2, this]; unfold shiftedGap; push_cast; ring
    have hDlim : ∀ ℓ : Fin d, k < ℓ →
        Tendsto (fun n : ℕ => ((Dn (ς n) k ℓ : ℕ) : ℝ) / n) atTop (𝓝 (δ ℓ)) := by
      intro ℓ hℓ
      have := (hΔlim ℓ hℓ).add (hconst (((ℓ : ℕ) : ℝ) - ((k : ℕ) : ℝ)))
      rw [add_zero] at this
      refine this.congr (fun n => ?_)
      rw [hDn n ℓ hℓ, add_div]
    have hMlim : Tendsto (fun n : ℕ => (∑ ℓ, (mv n ℓ : ℝ)) / n) atTop (𝓝 (∑ ℓ, Rinf ℓ)) := by
      have := tendsto_finset_sum (univ : Finset (Fin d)) (fun ℓ _ => hmlim ℓ)
      refine this.congr (fun n => ?_)
      rw [Finset.sum_div]
    -- Fx → Φ
    have hF : Tendsto (fun n : ℕ => Fx n (ς n) k (mv n)) atTop (𝓝 Φ) := by
      have h1 : Tendsto (fun n : ℕ => (gEnt ((∑ ℓ, (mv n ℓ : ℝ)) / n) - ∑ ℓ, gEnt ((mv n ℓ : ℝ) / n)) +
          ∑ ℓ ∈ univ.filter (k < ·), (gEnt ((mv n ℓ : ℝ) / n) + gEnt ((Dn (ς n) k ℓ : ℝ) / n) -
            gEnt (((Dn (ς n) k ℓ : ℝ) + mv n ℓ) / n))) atTop
          (𝓝 ((gEnt (∑ ℓ, Rinf ℓ) - ∑ ℓ, gEnt (Rinf ℓ)) +
            ∑ ℓ ∈ univ.filter (k < ·), (gEnt (Rinf ℓ) + gEnt (δ ℓ) - gEnt (δ ℓ + Rinf ℓ)))) := by
        apply Tendsto.add
        · apply Tendsto.sub
          · exact (hg.tendsto _).comp hMlim
          · exact tendsto_finset_sum _ (fun ℓ _ => (hg.tendsto _).comp (hmlim ℓ))
        · apply tendsto_finset_sum
          intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          apply Tendsto.sub
          · exact ((hg.tendsto _).comp (hmlim ℓ)).add ((hg.tendsto _).comp (hDlim ℓ hℓ))
          · have := (hDlim ℓ hℓ).add (hmlim ℓ)
            refine ((hg.tendsto _).comp this).congr (fun n => ?_)
            simp only [Function.comp, add_div]
      have hval : (gEnt (∑ ℓ, Rinf ℓ) - ∑ ℓ, gEnt (Rinf ℓ)) +
          ∑ ℓ ∈ univ.filter (k < ·), (gEnt (Rinf ℓ) + gEnt (δ ℓ) - gEnt (δ ℓ + Rinf ℓ)) = Φ := by
        rw [hΦ]
        unfold phiRate
        have hsplit : ∑ ℓ, gEnt (Rinf ℓ) =
            (∑ ℓ ∈ univ.filter (· < k), gEnt (Rinf ℓ)) + gEnt (Rinf k) +
              ∑ ℓ ∈ univ.filter (k < ·), gEnt (Rinf ℓ) := by
          rw [← sum_filter_add_sum_filter_not univ (· < k)]
          have : univ.filter (fun j => ¬ j < k) = insert k (univ.filter (k < ·)) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt, Fin.le_iff_val_le_val,
              Fin.lt_iff_val_lt_val, Fin.ext_iff]
            omega
          rw [this, sum_insert (by simp)]
          ring
        have hzero : ∑ ℓ ∈ univ.filter (· < k), gEnt (Rinf ℓ) = 0 := by
          apply sum_eq_zero
          intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          rw [hRk ℓ hℓ]; simp [gEnt]
        rw [hsplit, hzero]
        simp only [sum_sub_distrib, sum_add_distrib]
        ring
      rw [← hval]
      exact h1.congr (fun n => rfl)
    -- Ex / n → 0
    have hE : Tendsto (fun n : ℕ => Ex K (ς n) k (mv n) tt / n) atTop (𝓝 0) := by
      have hL : ∀ (y : ℕ → ℝ), (∀ n, 0 ≤ y n) → ∀ L, Tendsto (fun n : ℕ => y n / n) atTop (𝓝 L) →
          Tendsto (fun n : ℕ => Real.log (y n + 1) / n) atTop (𝓝 0) := log_div_tendsto
      have hm'' : ∀ ℓ (c : ℕ), Tendsto (fun n : ℕ => ((c : ℝ) + mv n ℓ) / n) atTop (𝓝 (Rinf ℓ)) := by
        intro ℓ c
        have := (hconst (c : ℝ)).add (hmlim ℓ)
        rw [zero_add] at this
        refine this.congr (fun n => ?_)
        rw [add_div]
      have z1 : Tendsto (fun n : ℕ => K * (Real.log ((∑ ℓ, (mv n ℓ : ℝ)) + 1) / n +
          ∑ ℓ, Real.log ((mv n ℓ : ℝ) + 1) / n)) atTop (𝓝 0) := by
        have a1 := hL (fun n => ∑ ℓ, (mv n ℓ : ℝ)) (fun n => sum_nonneg (fun _ _ => Nat.cast_nonneg _)) _ hMlim
        have a2 : Tendsto (fun n : ℕ => ∑ ℓ, Real.log ((mv n ℓ : ℝ) + 1) / n) atTop (𝓝 0) := by
          have := tendsto_finset_sum (univ : Finset (Fin d))
            (fun ℓ _ => hL (fun n => (mv n ℓ : ℝ)) (fun n => Nat.cast_nonneg _) _ (hmlim ℓ))
          simpa using this
        have := (a1.add a2).const_mul K
        simpa using this
      have z2 : Tendsto (fun n : ℕ => ∑ ℓ ∈ univ.filter (· < k), (((tt ℓ.val : ℝ) + mv n ℓ) / n * Real.log 2))
          atTop (𝓝 0) := by
        have := tendsto_finset_sum (univ.filter (· < k)) (fun ℓ (hℓ : ℓ ∈ univ.filter (· < k)) =>
          (hm'' ℓ (tt ℓ.val)).mul_const (Real.log 2))
        have hz : ∑ ℓ ∈ univ.filter (· < k), Rinf ℓ * Real.log 2 = 0 := by
          apply sum_eq_zero; intro ℓ hℓ
          simp only [mem_filter, mem_univ, true_and] at hℓ
          rw [hRk ℓ hℓ, zero_mul]
        rw [hz] at this
        exact this
      have z3 : Tendsto (fun n : ℕ => ∑ ℓ ∈ univ.filter (k < ·),
          (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv n ℓ + 1) / n +
            Real.log ((Dn (ς n) k ℓ : ℝ) + 1) / n + Real.log ((Dn (ς n) k ℓ : ℝ) + mv n ℓ + 1) / n) +
            (tt (ℓ.val - 1) : ℝ) * (Real.log ((mv n ℓ : ℝ) + tt (ℓ.val - 1) + 1) / n))) atTop (𝓝 0) := by
        have := tendsto_finset_sum (univ.filter (k < ·)) (fun ℓ (hℓ : ℓ ∈ univ.filter (k < ·)) => by
          simp only [mem_filter, mem_univ, true_and] at hℓ
          have b1 := hL (fun n => (tt (ℓ.val - 1) : ℝ) + mv n ℓ) (fun n => by positivity) _
            (hm'' ℓ (tt (ℓ.val - 1)))
          have b2 := hL (fun n => (Dn (ς n) k ℓ : ℝ)) (fun n => Nat.cast_nonneg _) _ (hDlim ℓ hℓ)
          have hDm : Tendsto (fun n : ℕ => ((Dn (ς n) k ℓ : ℝ) + mv n ℓ) / n) atTop
              (𝓝 (δ ℓ + Rinf ℓ)) := by
            have := (hDlim ℓ hℓ).add (hmlim ℓ)
            refine this.congr (fun n => ?_)
            rw [add_div]
          have b3 := hL (fun n => (Dn (ς n) k ℓ : ℝ) + mv n ℓ) (fun n => by positivity) _ hDm
          have hmt : Tendsto (fun n : ℕ => ((mv n ℓ : ℝ) + tt (ℓ.val - 1)) / n) atTop (𝓝 (Rinf ℓ)) := by
            refine (hm'' ℓ (tt (ℓ.val - 1))).congr (fun n => ?_)
            ring
          have b4 := hL (fun n => (mv n ℓ : ℝ) + tt (ℓ.val - 1)) (fun n => by positivity) _ hmt
          have := ((b1.add b2).add b3).const_mul K |>.add (b4.const_mul (tt (ℓ.val - 1) : ℝ))
          simp only [add_zero, mul_zero] at this
          exact this)
        simpa using this
      have z1' : Tendsto (fun n : ℕ => K * (Real.log ((∑ ℓ, (mv n ℓ : ℝ)) + 1) +
          ∑ ℓ, Real.log ((mv n ℓ : ℝ) + 1)) / n) atTop (𝓝 0) :=
        z1.congr (fun n => by rw [mul_div_assoc, add_div, sum_div])
      have z2' : Tendsto (fun n : ℕ => (∑ ℓ ∈ univ.filter (· < k),
          (((tt ℓ.val : ℝ) + mv n ℓ) * Real.log 2)) / n) atTop (𝓝 0) :=
        z2.congr (fun n => by rw [sum_div]; apply sum_congr rfl; intro ℓ _; ring)
      have z3' : Tendsto (fun n : ℕ => (∑ ℓ ∈ univ.filter (k < ·),
          (K * (Real.log ((tt (ℓ.val - 1) : ℝ) + mv n ℓ + 1) +
            Real.log ((Dn (ς n) k ℓ : ℝ) + 1) + Real.log ((Dn (ς n) k ℓ : ℝ) + mv n ℓ + 1)) +
            (tt (ℓ.val - 1) : ℝ) * Real.log ((mv n ℓ : ℝ) + tt (ℓ.val - 1) + 1))) / n) atTop (𝓝 0) :=
        z3.congr (fun n => by rw [sum_div]; apply sum_congr rfl; intro ℓ _; ring)
      have := (z1'.add z2').add z3'
      simp only [add_zero] at this
      refine this.congr (fun n => ?_)
      unfold Ex
      rw [add_div, add_div]
    have := (hF.sub (tendsto_const_nhds (x := Φ))).add hE
    simp only [sub_self, add_zero] at this
    exact this
  · -- the pointwise bound
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := num_le_Ub n (ς n) (hς n) k (mv n) (hmv n) tt
    have h2 := logUb_le K hK n hn (ς n) k (mv n) tt
    have hU := Ub_pos (ς n) k (mv n) tt
    calc intensiveNumerator (ς n) k (mv n) tt ≤ Ub (ς n) k (mv n) tt := h1
      _ = Real.exp (Real.log (Ub (ς n) k (mv n) tt)) := (Real.exp_log hU).symm
      _ ≤ Real.exp (n * Fx n (ς n) k (mv n) + Ex K (ς n) k (mv n) tt) := Real.exp_le_exp.mpr h2
      _ = Real.exp ((n : ℝ) * Φ + (n : ℝ) * ((Fx n (ς n) k (mv n) - Φ) + Ex K (ς n) k (mv n) tt / n)) := by
          congr 1; field_simp; ring
