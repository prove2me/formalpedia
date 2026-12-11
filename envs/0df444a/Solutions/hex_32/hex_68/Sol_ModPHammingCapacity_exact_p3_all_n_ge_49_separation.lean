-- Prove2me | solution 1 for ModPHammingCapacity.exact_p3_all_n_ge_49_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:42:59.284317+00:00
-- url     : https://prove2.me/submissions/43e7f968-8a2f-4049-b3ae-14060e82722a

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem zwMul_comm' (u v : Int × Int) : zwMul u v = zwMul v u := by
  simp only [zwMul]; ext <;> simp <;> ring

theorem zwMul_assoc' (u v w : Int × Int) : zwMul (zwMul u v) w = zwMul u (zwMul v w) := by
  simp only [zwMul]; ext <;> simp <;> ring

theorem zwPow_add' (b : Int × Int) (a c : Nat) :
    zwPow b (a + c) = zwMul (zwPow b a) (zwPow b c) := by
  induction c with
  | zero => simp [zwPow, zwMul]
  | succ c ih =>
    rw [← Nat.add_assoc, zwPow, ih, zwPow, zwMul_assoc']

theorem zwPow11_six : zwPow (1,1) 6 = (1,0) := by decide
theorem zwPow1m1_six : zwPow (1,-1) 6 = (-27,0) := by decide

theorem zwPow11_mod (m : Nat) : zwPow (1,1) m = zwPow (1,1) (m % 6) := by
  conv_lhs => rw [← Nat.div_add_mod m 6]
  rw [zwPow_add']
  have : ∀ q : Nat, zwPow (1,1) (6*q) = (1,0) := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, zwPow_add', ih, zwPow11_six]; decide
  rw [this]; simp [zwMul]

theorem zwMul_scalar (z : Int × Int) (c : Int) : zwMul z (c,0) = (z.1*c, z.2*c) := by
  simp [zwMul]

theorem trace_mul_scalar (z : Int × Int) (c : Int) : zwTrace (zwMul z (c,0)) = c * zwTrace z := by
  simp [zwMul, zwTrace]; ring

theorem trace_unit_cases (m : Nat) :
    zwTrace (zwPow (1,1) m) = 2 ∨ zwTrace (zwPow (1,1) m) = 1 ∨
    zwTrace (zwPow (1,1) m) = -1 ∨ zwTrace (zwPow (1,1) m) = -2 := by
  rw [zwPow11_mod]
  have h : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize m % 6 = r at h
  interval_cases r <;> decide

theorem T_period (d j r : Nat) :
    zwTrace (zwMul (zwPow (1,1) d) (zwPow (1,-1) (6*j+r))) =
      (-27)^j * zwTrace (zwMul (zwPow (1,1) d) (zwPow (1,-1) r)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : 6*(j+1)+r = (6*j+r) + 6 := by ring
    rw [this, zwPow_add', zwPow1m1_six]
    have e : zwMul (zwPow (1,1) d) (zwMul (zwPow (1,-1) (6*j+r)) (-27,0))
       = zwMul (zwMul (zwPow (1,1) d) (zwPow (1,-1) (6*j+r))) (-27,0) := by
      rw [zwMul_assoc']
    rw [e, trace_mul_scalar, ih]; ring

def cc (k : Nat) : Int := if k % 2 = 0 then 2 else 3

theorem T_base (d r : Nat) (hr : r < 6) :
    |zwTrace (zwMul (zwPow (1,1) d) (zwPow (1,-1) r))| ≤ cc r * 3^(r/2) := by
  rw [zwPow11_mod]
  have h : d % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize d % 6 = s at h
  interval_cases s <;> interval_cases r <;> decide

theorem T_bound (d k : Nat) :
    zwTrace (zwMul (zwPow (1,1) d) (zwPow (1,-1) k)) ≤ cc k * 3^(k/2) := by
  have hk : k = 6*(k/6) + k%6 := (Nat.div_add_mod k 6).symm
  have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hcc : cc k = cc (k%6) := by unfold cc; have : k%2 = (k%6)%2 := by omega
                                   rw [this]
  rw [hcc]
  conv_lhs => rw [hk]
  conv_rhs => rw [show k/2 = 3*(k/6) + (k%6)/2 by omega]
  rw [T_period]
  have hb := T_base d (k%6) hr
  rw [pow_add, pow_mul]
  have h27 : |(-27:Int)^(k/6)| = 27^(k/6) := by rw [abs_pow]; norm_num
  calc _ ≤ |(-27:Int)^(k/6) * zwTrace (zwMul (zwPow (1,1) d) (zwPow (1,-1) (k%6)))| := le_abs_self _
    _ = 27^(k/6) * |zwTrace (zwMul (zwPow (1,1) d) (zwPow (1,-1) (k%6)))| := by rw [abs_mul, h27]
    _ ≤ 27^(k/6) * (cc (k%6) * 3^((k%6)/2)) := by gcongr
    _ = _ := by norm_num; ring

theorem cc_mono (k n : Nat) (h : k ≤ n) : cc k * 3^(k/2) ≤ cc n * 3^(n/2) := by
  unfold cc
  have h3 : ∀ a b : Nat, a ≤ b → (3:Int)^a ≤ 3^b := fun a b hab => pow_le_pow_right₀ (by norm_num) hab
  have hp : (0:Int) < 3^(n/2) := by positivity
  by_cases hk : k % 2 = 0 <;> by_cases hn : n % 2 = 0 <;> simp only [hk, hn, if_true, if_false]
  · have := h3 (k/2) (n/2) (by omega); linarith
  · have := h3 (k/2) (n/2) (by omega); linarith
  · have := h3 (k/2+1) (n/2) (by omega); rw [pow_succ] at this; linarith
  · have := h3 (k/2) (n/2) (by omega); linarith

theorem T_pos (n : Nat) (hn : 12 ≤ n) : ∃ k, 1 ≤ k ∧ k ≤ n ∧
    0 < zwTrace (zwMul (zwPow (1,1) (n-k)) (zwPow (1,-1) k)) := by
  have hu := trace_unit_cases n
  have key : ∀ j, 1 ≤ j → 6*j ≤ n → zwPow (1,1) (n - 6*j) = zwPow (1,1) n := by
    intro j hj hjn
    have : n = (n - 6*j) + 6*j := by omega
    conv_rhs => rw [this, zwPow_add']
    have : ∀ q : Nat, zwPow (1,1) (6*q) = (1,0) := by
      intro q; induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, zwPow_add', ih, zwPow11_six]; decide
    rw [this]; simp [zwMul]
  have p6 : zwPow (1,-1) 6 = (-27,0) := zwPow1m1_six
  have p12 : zwPow (1,-1) 12 = (729,0) := by decide
  have hneg : zwTrace (zwPow (1,1) n) < 0 ∨ 0 < zwTrace (zwPow (1,1) n) := by omega
  rcases hneg with h | h
  · refine ⟨6, by norm_num, by omega, ?_⟩
    have := key 1 (by norm_num) (by omega)
    simp only [Nat.mul_one] at this
    rw [this, p6, trace_mul_scalar]; omega
  · refine ⟨12, by norm_num, by omega, ?_⟩
    have := key 2 (by norm_num) (by omega)
    have e : n - 12 = n - 6*2 := rfl
    rw [e, this, p12, trace_mul_scalar]; omega

theorem aux_ge (n : Nat) (x : Int) : ∀ m, 1 ≤ m → (∀ k, 1 ≤ k → k ≤ m → x ≤ barLambdaP3 n k) →
    x ≤ barLambdaMinAux n m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro h
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [barLambdaMinAux]; exact h 1 le_rfl le_rfl
    · have : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
      obtain ⟨m', rfl⟩ := this
      simp only [barLambdaMinAux, intMin]
      split_ifs
      · exact ih hpos (fun k hk1 hk2 => h k hk1 (by omega))
      · exact h _ (by omega) le_rfl

theorem aux_le (n : Nat) (y : Int) : ∀ m, (∃ k, 1 ≤ k ∧ k ≤ m ∧ barLambdaP3 n k ≤ y) →
    barLambdaMinAux n m ≤ y := by
  intro m
  induction m with
  | zero => intro ⟨k, h1, h2, _⟩; omega
  | succ m ih =>
    rintro ⟨k, h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : k = 1 := by omega
      subst this; simpa [barLambdaMinAux] using h3
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
      simp only [barLambdaMinAux, intMin]
      split_ifs with hc
      · by_cases hk : k ≤ m' + 1
        · exact ih ⟨k, h1, hk, h3⟩
        · have : k = m' + 1 + 1 := by omega
          subst this; omega
      · by_cases hk : k ≤ m' + 1
        · have := ih ⟨k, h1, hk, h3⟩; omega
        · have : k = m' + 1 + 1 := by omega
          subst this; exact h3

def WW (n : Nat) : Int := cc n * 3^(n/2)

theorem numeric (n : Nat) (hn : 49 ≤ n) :
    ((n * (n+1) : Nat) : Int) * (WW n + 2) + 10 ≤ 2^(n+2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 50
    · have : n = 49 ∨ n = 50 := by omega
      rcases this with rfl | rfl <;> (unfold WW cc; norm_num)
    · have ih' := ih (n-2) (by omega) (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
      simp only [Nat.add_sub_cancel] at ih'
      have hW : WW (m+2) = 3 * WW m := by
        unfold WW cc
        have : (m+2)/2 = m/2+1 := by omega
        have h2 : (m+2)%2 = m%2 := by omega
        rw [this, h2, pow_succ]; ring
      rw [hW]
      have e2 : (2:Int)^(m+2+2) = 4 * 2^(m+2) := by ring
      rw [e2]
      have hm : (49:Int) ≤ m := by exact_mod_cast (by omega : 49 ≤ m)
      have hWpos : 0 ≤ WW m := by unfold WW cc; split_ifs <;> positivity
      push_cast at ih' ⊢
      have h1 : 3*(((m:Int)+2)*((m:Int)+2+1)) ≤ 4*((m:Int)*((m:Int)+1)) := by nlinarith
      have hq : 0 ≤ (m:Int)*((m:Int)+1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 hWpos]

theorem solution :
    ∀ n : Nat, 49 ≤ n →
      barLambdaMinP3 n < 0 ∧
      barDegP3 n + (-barLambdaMinP3 n) > ((1 + n + n * (n - 1) / 2 : Nat) : Int) * (-barLambdaMinP3 n) := by
  intro n hn
  have hlam : ∀ k, barLambdaP3 n k = (-(zwTrace (zwMul (zwPow (1,1) (n-k)) (zwPow (1,-1) k)))) / 3 := fun k => rfl
  have hlow : -((WW n + 2) / 3) ≤ barLambdaMinP3 n := by
    apply aux_ge _ _ _ (by omega)
    intro k hk1 hk2
    rw [hlam]
    have h1 := T_bound (n-k) k
    have h2 := cc_mono k n hk2
    unfold WW
    omega
  obtain ⟨k, hk1, hk2, hk3⟩ := T_pos n (by omega)
  have hneg : barLambdaMinP3 n ≤ -1 := by
    apply aux_le _ _ _ ⟨k, hk1, hk2, ?_⟩
    rw [hlam]; omega
  refine ⟨by omega, ?_⟩
  set L := -barLambdaMinP3 n with hL
  have hLle : 3 * L ≤ WW n + 2 := by omega
  have hM : ((1 + n + n * (n - 1) / 2 : Nat) : Int) = 1 + ((n * (n+1) / 2 : Nat) : Int) := by
    have : 1 + n + n*(n-1)/2 = 1 + n*(n+1)/2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (m+1)*(m+1+1) = (m+1)*m + 2*(m+1) := by ring
      rw [this]; omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hnum := numeric n hn
  have hev : 2 ∣ n * (n+1) := (Nat.even_mul_succ_self n).two_dvd
  set q := n * (n+1) / 2 with hq
  have hq2 : n * (n+1) = 2 * q := by omega
  have hdeg : 3 * barDegP3 n ≥ 2 * 2^n - 4 := by
    unfold barDegP3
    have := (trace_unit_cases n)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    omega
  rw [hM]
  rw [hq2] at hnum
  push_cast at hnum
  have h4 : (q:Int) * (3 * L) ≤ q * (WW n + 2) := mul_le_mul_of_nonneg_left hLle (by positivity)
  have : (2:Int)^(n+2) = 4 * 2^n := by ring
  nlinarith
