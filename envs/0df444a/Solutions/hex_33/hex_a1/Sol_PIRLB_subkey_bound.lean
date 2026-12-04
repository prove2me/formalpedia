-- Prove2me | solution 1 for PIRLB.subkey_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T16:42:06.351979+00:00
-- url     : https://prove2.me/submissions/5caeb8bb-57cb-4200-9f4e-ea8cc8f72d96

import Definitions.hex_f3.hex_64.Def_PIRLB

open PIRLB Finset
noncomputable section
private def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

private noncomputable def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem ind_nn (P : Prop) : 0 ≤ ind P := by
  classical
  unfold ind
  split <;> norm_num

private theorem avg_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem avg_nonneg {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

private theorem avg_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]
  rw [Finset.sum_comm]

private theorem avg_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem avg_pow {α : Type*} [Fintype α] (g : α → ℝ) (m : ℕ) :
    (avg g)^m = avg (fun q : Fin m → α => ∏ i, g (q i)) := by
  classical
  have hs := Fintype.prod_sum (fun (_ : Fin m) (a : α) => g a)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hs
  simp only [avg, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hs]

private theorem avg_jensen {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (h : ∀ x, 0 ≤ g x) (m : ℕ) :
    (avg g)^m ≤ avg (fun x => g x ^ m) := by
  classical
  let w := (Fintype.card α : ℝ)⁻¹
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : ∑ _x : α, w = 1 := by simp [w, hc]
  have h' := (convexOn_pow (𝕜 := ℝ) m).map_sum_le
    (t := (Finset.univ : Finset α)) (w := fun _ => w) (p := g)
    (fun _ _ => (by dsimp [w]; positivity)) hw (fun x _ => h x)
  simpa only [avg, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul, w] using h'

private theorem ind_forall {α : Type*} [Fintype α] (P : α → Prop) :
    (∏ i, ind (P i)) = ind (∀ i, P i) := by
  classical
  by_cases h : ∀ i, P i <;> simp [ind, Fintype.prod_boole, h]

private theorem avg_prob {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop) :
    prob P = avg (fun a : α => avg (fun b : β => ind (P (a,b)))) := by
  classical
  unfold prob avg
  rw [← Finset.sum_boole (R := ℝ) P, Fintype.sum_prod_type]
  simp only [ind, ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]

-- A consistent system of coordinate constraints has the same number of solutions
-- as the homogeneous system, by translating by any one satisfying database.
private theorem fixed_constraints {n k m : ℕ} (qs : Fin m → Batch n k)
    (ans : Fin m → Fin k → Bool) :
    avg (fun d : DB n => ind (∀ i j, d (qs i j) = ans i j)) ≤
      avg (fun z : DB n => ind (∀ i j, z (qs i j) = false)) := by
  classical
  by_cases he : ∃ d : DB n, ∀ i j, d (qs i j) = ans i j
  · obtain ⟨d₀, hd₀⟩ := he
    let e : DB n ≃ DB n :=
      { toFun := fun d j => xor (d j) (d₀ j)
        invFun := fun d j => xor (d j) (d₀ j)
        left_inv := by intro d; funext j; change xor (xor (d j) (d₀ j)) (d₀ j) = d j; cases d j <;> cases d₀ j <;> rfl
        right_inv := by intro d; funext j; change xor (xor (d j) (d₀ j)) (d₀ j) = d j; cases d j <;> cases d₀ j <;> rfl }
    apply le_of_eq
    unfold avg
    congr 1
    apply Fintype.sum_equiv e
    intro d
    congr 1
    apply propext
    have bit (i : Fin m) (j : Fin k) :
        d (qs i j) = ans i j ↔ e d (qs i j) = false := by
      change _ ↔ xor _ _ = false
      rw [hd₀]
      cases d (qs i j) <;> cases ans i j <;> decide
    exact ⟨fun h i j => (bit i j).mp (h i j), fun h i j => (bit i j).mpr (h i j)⟩
  · apply avg_mono
    intro d
    have hd : ¬ ∀ i j, d (qs i j) = ans i j := fun h => he ⟨d,h⟩
    simpa [ind, hd] using ind_nn (∀ i j, d (qs i j) = false)

private theorem fixed_advice {n k m : ℕ} (guess : Batch n k → Fin k → Bool) :
    avg (fun d : DB n => (avg (fun q : Batch n k => ind (guess q = read d q)))^m) ≤
      avg (fun z : DB n => (avg (fun i : Fin n => ind (z i = false)))^(k*m)) := by
  classical
  simp_rw [avg_pow (fun q : Batch n k => _) m, ind_forall]
  rw [avg_swap]
  calc
    _ ≤ avg (fun qs : Fin m → Batch n k =>
        avg (fun z : DB n => ind (∀ i j, z (qs i j) = false))) := by
      apply avg_mono
      intro qs
      convert fixed_constraints qs (fun i => guess (qs i)) using 1
      congr 1
      funext d
      congr 1
      exact propext ⟨fun h i j => (congrFun (h i) j).symm,
        fun h i => funext fun j => (h i j).symm⟩
    _ = _ := by
      rw [avg_swap]
      congr 1
      funext z
      rw [pow_mul, avg_pow (fun i : Fin n => _) k]
      rw [avg_pow _ m]
      simp_rw [ind_forall]

private theorem zero_average {n : ℕ} (hn : 0 < n) (d : DB n) :
    avg (fun i : Fin n => ind (d i = false)) =
      1 - (∑ i, ind (d i = true)) / n := by
  have h (i : Fin n) : ind (d i = false) = 1-ind (d i = true) := by
    cases d i <;> simp [ind]
  simp only [avg, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div]
  rw [div_self (by exact_mod_cast hn.ne')]

private theorem exp_average {n : ℕ} (r : ℝ) :
    avg (fun d : DB n => Real.exp (-r * ∑ i, ind (d i = true))) =
      ((1 + Real.exp (-r)) / 2)^n := by
  classical
  have h (d : DB n) : Real.exp (-r * ∑ i, ind (d i = true)) =
      ∏ i, Real.exp (-r * ind (d i = true)) := by rw [Finset.mul_sum, Real.exp_sum]
  simp only [avg, h, DB, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, div_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => Real.exp (-r * ind (b=true)))]
  simp [ind, add_comm]

private theorem subkey_occupancy_moment {n k t : ℕ} (hn : 0 < n)
    (A₁ : DB n → Fin (2 ^ t))
    (A₂ : Batch n k → Fin (2 ^ t) → Fin k → Bool)
    (m : ℕ) (hm : 0 < m) :
    (subkeySuccess A₁ A₂) ^ m ≤
      (2 : ℝ) ^ t * ((1 + Real.exp (-((m : ℝ) * k / n))) / 2) ^ n := by
  classical
  let f (d : DB n) (a : Fin (2^t)) := avg fun q : Batch n k => ind (A₂ q a = read d q)
  have hf (d : DB n) (a : Fin (2^t)) : 0 ≤ f d a := avg_nonneg fun _ => ind_nn _
  have hp : subkeySuccess A₁ A₂ = avg (fun d => f d (A₁ d)) := avg_prob _
  let r := (m : ℝ) * k / n
  have hbatch (d : DB n) :
      (avg (fun i : Fin n => ind (d i = false))) ^ (k*m) ≤
        Real.exp (-r * ∑ i, ind (d i = true)) := by
    have hx := Real.add_one_le_exp (-(∑ i, ind (d i = true)) / n)
    have hstep : avg (fun i : Fin n => ind (d i = false)) ≤
        Real.exp (-(∑ i, ind (d i = true)) / n) := by
      rw [zero_average hn]
      simpa only [neg_div, sub_eq_add_neg, add_comm] using hx
    apply (pow_le_pow_left₀ (avg_nonneg fun _ => ind_nn _) hstep (k*m)).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [r]
    push_cast
    ring
  rw [hp]
  calc
    _ ≤ avg (fun d => f d (A₁ d) ^ m) := avg_jensen _ (fun d => hf d _) m
    _ ≤ avg (fun d => ∑ a, f d a ^ m) :=
      avg_mono (fun d => Finset.single_le_sum (f := fun a => f d a ^ m)
        (fun a _ => pow_nonneg (hf d a) m) (Finset.mem_univ (A₁ d)))
    _ = ∑ a, avg (fun d => f d a ^ m) := avg_sum _
    _ ≤ ∑ _a : Fin (2^t), ((1+Real.exp (-r))/2)^n := by
      apply Finset.sum_le_sum
      intro a _
      exact (fixed_advice (m := m) (fun q => A₂ q a)).trans
        ((avg_mono hbatch).trans_eq (exp_average r))
    _ = _ := by simp [r]


private theorem occupancy_scalar (r : ℝ) (hl : 2 ≤ r) (hu : r ≤ 7/3) :
    1 + Real.exp (-r) ≤ (2 : ℝ) ^ (1/2 - 3*r/20) := by
  let b := 1/2 - 3*r/20
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hprod : 1/5 ≤ (r-1)*b := by
    dsimp [b]
    nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (show 0 ≤ 7/20-3*r/20 by linarith)]
  have he2 : (7.28 : ℝ) < Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 2.7)]
  have hlog : (0.69:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hconst : 5 ≤ Real.exp 2 * Real.log 2 :=
    le_trans (by norm_num : (5:ℝ) ≤ 7.28 * 0.69)
      (mul_le_mul he2.le hlog.le (by norm_num) (Real.exp_pos _).le)
  have hexp : Real.exp 2 * (r-1) ≤ Real.exp r := by
    calc
      _ ≤ Real.exp 2 * Real.exp (r-2) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (r-2)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hone : 1 ≤ Real.exp r * (Real.log 2 * b) := by
    calc
      (1:ℝ) = 5*(1/5) := by norm_num
      _ ≤ (Real.exp 2 * Real.log 2) * ((r-1)*b) :=
        mul_le_mul hconst hprod (by norm_num) (by positivity)
      _ = (Real.exp 2 * (r-1)) * (Real.log 2 * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (mul_nonneg (by positivity) hb)
  have hinv : Real.exp (-r) ≤ Real.log 2 * b := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos r)]
    linarith only [hone]
  change 1 + Real.exp (-r) ≤ (2 : ℝ) ^ b
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [Real.add_one_le_exp (Real.log 2 * b)]

private theorem subkey_occupancy_exponent {n k t : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : 2 * t ≤ n) (hkn : (k : ℝ) ≤ (n : ℝ) / 3) :
    ∃ m : ℕ, 0 < m ∧
      (2 : ℝ) ^ t * ((1 + Real.exp (-((m : ℝ) * k / n))) / 2) ^ n ≤
        ((2 : ℝ) ^ (-(0.15 * (k : ℝ)))) ^ m := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht' : 2 * (t:ℝ) ≤ n := by exact_mod_cast ht
  let m := ⌈2 * (n:ℝ) / k⌉₊
  have hml := Nat.le_ceil (2 * (n:ℝ) / k)
  have hmu := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * n / k by positivity)
  change 2 * (n:ℝ) / k ≤ (m:ℝ) at hml
  change (m:ℝ) < 2 * (n:ℝ) / k + 1 at hmu
  have hm' : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hml
  refine ⟨m, by exact_mod_cast hm', ?_⟩
  let r := (m:ℝ) * k / n
  have hr : r * n = (m:ℝ)*k := by dsimp [r]; field_simp
  have hrlo : 2 ≤ r := by
    apply (le_div_iff₀ hn').2
    linarith [(div_le_iff₀ hk').1 hml]
  have hrhi : r ≤ 7/3 := by
    apply (div_le_iff₀ hn').2
    have hsub : (m:ℝ)-1 < 2*n/k := by linarith
    nlinarith [(lt_div_iff₀ hk').1 hsub]
  have hbase : (1 + Real.exp (-r))/2 ≤ (2:ℝ) ^ (1/2-3*r/20-1) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
    exact div_le_div_of_nonneg_right (occupancy_scalar r hrlo hrhi) (by norm_num)
  calc
    _ ≤ (2:ℝ)^t * ((2:ℝ) ^ (1/2-3*r/20-1))^n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hbase n
    _ = (2:ℝ) ^ ((t:ℝ)+(1/2-3*r/20-1)*n) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      simp only [Real.rpow_natCast]
    _ ≤ (2:ℝ) ^ ((-(0.15*(k:ℝ)))*(m:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [hr, ht']
    _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]


theorem solution : ∃ N : ℕ, ∀ n ≥ N, ∀ t k : ℕ,
    2 * t ≤ n → 1000 * Real.logb 2 n ≤ k → (k : ℝ) ≤ 0.19 * n →
    ∀ (A₁ : DB n → Fin (2 ^ t))
      (A₂ : Batch n k → Fin (2 ^ t) → Fin k → Bool),
      subkeySuccess A₁ A₂ ≤ (2 : ℝ) ^ (-(0.15 * (k : ℝ))) := by
  refine ⟨2, ?_⟩
  intro n hn t k ht hlog hkn A₁ A₂
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn1
  have hk : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hthird : (k : ℝ) ≤ (n : ℝ) / 3 := by linarith
  obtain ⟨m, hm, hbound⟩ :=
    subkey_occupancy_exponent (by omega : 0 < n) hk ht hthird
  exact le_of_pow_le_pow_left₀ hm.ne' (by positivity)
    ((subkey_occupancy_moment (by omega : 0 < n) A₁ A₂ m hm).trans hbound)
