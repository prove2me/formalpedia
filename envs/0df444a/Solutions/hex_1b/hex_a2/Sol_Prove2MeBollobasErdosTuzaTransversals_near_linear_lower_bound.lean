-- Prove2me | solution 1 for Prove2MeBollobasErdosTuzaTransversals.near_linear_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T09:04:47.0452+00:00
-- url     : https://prove2.me/submissions/25696f7d-f317-4a4d-81d2-ae41c8912f99

import Definitions.hex_6c.hex_62.Def_Prove2MeBollobasErdosTuzaTransversals

open Prove2MeBollobasErdosTuzaTransversals

open scoped BigOperators


def tri : ℕ → ℕ | 0 => 0 | t+1 => tri t + t

private lemma tn_tri_two (t : ℕ) : 2 * tri t + t = t * t := by
  induction t with
  | zero => simp [tri]
  | succ t ih => simp only [tri]; nlinarith only [ih]

private lemma tn_partC_real (c K n k L i a b : ℝ) (hKc : c * (K + 1) ≤ K - 2) (hc : 0 < c)
    (hb : 0 < b) (hL : 0 < L) (hkK : K ≤ k) (hn : n < (k + 1) * L)
    (hid : i * b = L * a) (ha : b * (K - 2) ≤ a * K) (hK3 : 3 ≤ K) : c * n ≤ k * i := by
  have hk0 : 0 ≤ k := by linarith only [hK3, hkK]
  have hkL : 0 ≤ k * L := mul_nonneg hk0 hL.le
  have h1 : n * K ≤ k * L * (K + 1) := by nlinarith only [hK3, hkK, hn, hL]
  have h2 : c * n * K ≤ k * L * (K - 2) := by
    have h2a : c * (n * K) ≤ c * (k * L * (K + 1)) := mul_le_mul_of_nonneg_left h1 hc.le
    have h2b : k * L * (c * (K + 1)) ≤ k * L * (K - 2) := mul_le_mul_of_nonneg_left hKc hkL
    have e1 : c * (n * K) = c * n * K := by ring
    have e2 : c * (k * L * (K + 1)) = k * L * (c * (K + 1)) := by ring
    linarith only [h2a, h2b, e1, e2]
  have h3 : k * L * (b * (K - 2)) ≤ k * L * (a * K) := mul_le_mul_of_nonneg_left ha hkL
  have h4 : (c * n) * (K * b) ≤ (k * i) * (K * b) := by
    have e1 : k * i * (K * b) = k * L * (a * K) := by
      calc k * i * (K * b) = k * (i * b) * K := by ring
        _ = k * L * (a * K) := by rw [hid]; ring
    rw [e1]
    have h4a : c * n * K * b ≤ k * L * (K - 2) * b := mul_le_mul_of_nonneg_right h2 hb.le
    have e2 : (c * n) * (K * b) = c * n * K * b := by ring
    have e3 : k * L * (K - 2) * b = k * L * (b * (K - 2)) := by ring
    linarith only [h4a, h3, e2, e3]
  have hKb : 0 < K * b := mul_pos (by linarith only [hK3]) hb
  exact le_of_mul_le_mul_right h4 hKb

private lemma tn_log_facts (x : ℝ) (hx : 3 ≤ x) :
    1 ≤ Real.log x ∧ Real.log x ≤ 2 * Real.sqrt x ∧ Real.log x ≤ x := by
  have hx0 : 0 < x := by linarith only [hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hx0]
    have h := Real.exp_one_lt_d9
    linarith only [hx, h]
  · have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    rw [Real.log_sqrt hx0.le] at h
    linarith only [h]
  · have h := Real.log_le_sub_one_of_pos hx0
    linarith only [h]

private lemma tn_core (K x y s T : ℝ) (hK : 3 ≤ K) (hx : 3 + 18 * K ^ 2 ≤ x) (hy1 : 1 ≤ y)
    (hy2 : y ≤ 2 * Real.sqrt x) (hs1 : 1 ≤ s) (hs2 : s ^ 2 * y = x)
    (hT1 : 2 * s ≤ T) (hT2 : T ≤ 3 * s) (hyl : y = Real.log x) :
    4 * x ≤ T ^ 2 * y ∧ Real.sqrt x < K * T ^ 2 + 1 ∧ K * (K * T ^ 2) ≤ Real.exp x ∧
    Real.log (K * T ^ 2 + 1) ≤ (Real.log (9 * (K + 1)) + 1) * y := by
  have hK2 : 0 ≤ 18 * K ^ 2 := by positivity
  have hx0 : 0 < x := by linarith only [hx, hK2]
  have hy0 : 0 < y := by linarith only [hy1]
  have hT4 : 4 * x ≤ T ^ 2 * y := by
    have h : 4 * s ^ 2 ≤ T ^ 2 := by nlinarith only [hT1, hs1]
    have h' := mul_le_mul_of_nonneg_right h hy0.le
    have e : 4 * s ^ 2 * y = 4 * x := by rw [← hs2]; ring
    linarith only [h', e]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hsqp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hT2sq : 2 * Real.sqrt x ≤ T ^ 2 := by
    have h1 : T ^ 2 * y ≤ T ^ 2 * (2 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hy2 (sq_nonneg T)
    have h2 : (2 * Real.sqrt x) * (2 * Real.sqrt x) ≤ T ^ 2 * (2 * Real.sqrt x) := by
      calc (2 * Real.sqrt x) * (2 * Real.sqrt x) = 4 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 4 * x := by rw [hsq]
        _ ≤ T ^ 2 * y := hT4
        _ ≤ T ^ 2 * (2 * Real.sqrt x) := h1
    exact le_of_mul_le_mul_right h2 (by linarith only [hsqp])
  have hsx : s ^ 2 ≤ x := by
    calc s ^ 2 = s ^ 2 * 1 := by ring
      _ ≤ s ^ 2 * y := mul_le_mul_of_nonneg_left hy1 (sq_nonneg s)
      _ = x := hs2
  have hT9 : T ^ 2 ≤ 9 * x := by
    have h : T ^ 2 ≤ 9 * s ^ 2 := by nlinarith only [hT1, hT2, hs1]
    linarith only [h, hsx]
  refine ⟨hT4, ?_, ?_, ?_⟩
  · have hKT : 1 * T ^ 2 ≤ K * T ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hK]) (sq_nonneg T)
    linarith only [hsqp, hT2sq, hKT]
  · have hexp := Real.quadratic_le_exp_of_nonneg hx0.le
    calc K * (K * T ^ 2) = K ^ 2 * T ^ 2 := by ring
      _ ≤ K ^ 2 * (9 * x) := mul_le_mul_of_nonneg_left hT9 (sq_nonneg K)
      _ = (18 * K ^ 2) * x / 2 := by ring
      _ ≤ x * x / 2 := by
          have h := mul_le_mul_of_nonneg_right (by linarith only [hx] : 18 * K ^ 2 ≤ x) hx0.le
          linarith only [h]
      _ ≤ 1 + x + x ^ 2 / 2 := by
          have e : x * x = x ^ 2 := by ring
          linarith only [e, hx0]
      _ ≤ Real.exp x := hexp
  · have hpos : 0 < K * T ^ 2 + 1 := by positivity
    have hle : K * T ^ 2 + 1 ≤ (9 * (K + 1)) * x := by
      have hT1' : 1 ≤ T ^ 2 := by nlinarith only [hT1, hs1]
      calc K * T ^ 2 + 1 ≤ K * T ^ 2 + T ^ 2 := by linarith only [hT1']
        _ = (K + 1) * T ^ 2 := by ring
        _ ≤ (K + 1) * (9 * x) := mul_le_mul_of_nonneg_left hT9 (by linarith only [hK])
        _ = (9 * (K + 1)) * x := by ring
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) hx0.ne'] at h1
    have h0 : 0 ≤ Real.log (9 * (K + 1)) := Real.log_nonneg (by linarith only [hK])
    have h2 : Real.log (9 * (K + 1)) * 1 ≤ Real.log (9 * (K + 1)) * y :=
      mul_le_mul_of_nonneg_left hy1 h0
    rw [← hyl] at h1
    linarith only [h1, h2]

private lemma tn_nat_part (c : ℝ) (hc : 0 < c) (K T q n : ℕ) (hK : 3 ≤ K)
    (hKc : c * ((K:ℝ) + 1) ≤ (K:ℝ) - 2) (htq : T * K ≤ q) (hq1 : 1 ≤ q) (hKq : K * q ≤ n)
    (hPT : n < K * (q * (q + 1) ^ (tri (T + 1) + (T + 1)))) :
    ∃ t : ℕ, q * (q + 1) ^ (tri t + t) ≤ n ∧
      c * n ≤ ((n / (q * (q + 1) ^ (tri t + t)) : ℕ) : ℝ) * ((q * (q - 1) ^ t * (q + 1) ^ (tri t) : ℕ) : ℝ) ∧
      n < K * (q + 1) ^ (2 * T + 2) * (q + 1) ^ (tri t) := by
  classical
  have hP : ∃ t, n < K * (q * (q + 1) ^ (tri (t + 1) + (t + 1))) := ⟨T, hPT⟩
  obtain ⟨t, ht_spec, htT, hmin⟩ : ∃ t, n < K * (q * (q + 1) ^ (tri (t + 1) + (t + 1))) ∧ t ≤ T ∧
      (∀ s < t, ¬ n < K * (q * (q + 1) ^ (tri (s + 1) + (s + 1)))) :=
    ⟨Nat.find hP, Nat.find_spec hP, Nat.find_min' hP hPT, fun s hs => Nat.find_min hP hs⟩
  have hLle : K * (q * (q + 1) ^ (tri t + t)) ≤ n := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa [tri] using hKq
    · have := hmin (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at this
      exact not_lt.mp this
  have hLpos : 0 < q * (q + 1) ^ (tri t + t) := by positivity
  refine ⟨t, le_trans (Nat.le_mul_of_pos_left _ (by omega)) hLle, ?_, ?_⟩
  · have hkK : K ≤ n / (q * (q + 1) ^ (tri t + t)) := (Nat.le_div_iff_mul_le hLpos).mpr hLle
    have hnk : n < (n / (q * (q + 1) ^ (tri t + t)) + 1) * (q * (q + 1) ^ (tri t + t)) := by
      have h1 := Nat.div_add_mod n (q * (q + 1) ^ (tri t + t))
      have h2 := Nat.mod_lt n hLpos
      rw [add_mul, one_mul]
      linarith only [h1, h2]
    have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have hcast1 : ((q - 1 : ℕ) : ℝ) = (q:ℝ) - 1 := by rw [Nat.cast_sub hq1]; simp
    have hqp : (0:ℝ) < (q:ℝ) + 1 := by positivity
    refine tn_partC_real c K n _ ((q:ℝ) * ((q:ℝ) + 1) ^ (tri t + t)) _ (((q:ℝ) - 1) ^ t)
      (((q:ℝ) + 1) ^ t) hKc hc (by positivity) (by positivity)
      (by exact_mod_cast hkK) ?_ ?_ ?_ (by exact_mod_cast hK)
    · have : ((n:ℕ):ℝ) < (((n / (q * (q + 1) ^ (tri t + t)) + 1) * (q * (q + 1) ^ (tri t + t)) : ℕ) : ℝ) := by
        exact_mod_cast hnk
      push_cast at this; exact this
    · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hcast1]; ring
    · have hB := one_add_mul_le_pow (show (-2:ℝ) ≤ -2 / ((q:ℝ) + 1) by
        rw [le_div_iff₀ hqp]; linarith only [hq1r]) t
      have heq : (q:ℝ) - 1 = ((q:ℝ) + 1) * (1 + -2 / ((q:ℝ) + 1)) := by
        field_simp; ring
      have htK : (t:ℝ) * K ≤ q := by
        have : t * K ≤ q := le_trans (Nat.mul_le_mul_right _ htT) htq
        exact_mod_cast this
      have h2 : (t:ℝ) * (2 / ((q:ℝ) + 1)) * K ≤ 2 := by
        rw [show (t:ℝ) * (2 / ((q:ℝ) + 1)) * K = 2 * ((t:ℝ) * K) / ((q:ℝ) + 1) by ring,
          div_le_iff₀ hqp]
        linarith only [htK]
      have h3 : (K:ℝ) - 2 ≤ (1 + -2 / ((q:ℝ) + 1)) ^ t * K := by
        have hKp : (0:ℝ) ≤ K := by positivity
        have hBK := mul_le_mul_of_nonneg_right hB hKp
        have e : (1 + (t:ℝ) * (-2 / ((q:ℝ) + 1))) * K = K - (t:ℝ) * (2 / ((q:ℝ) + 1)) * K := by ring
        linarith only [hBK, e, h2]
      rw [heq, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · have e : tri (t + 1) + (t + 1) = tri t + (2 * t + 1) := by simp only [tri]; ring
    rw [e, pow_add] at ht_spec
    have h1 : q * (q + 1) ^ (2 * t + 1) ≤ (q + 1) ^ (2 * T + 2) := by
      calc q * (q + 1) ^ (2 * t + 1) ≤ (q + 1) * (q + 1) ^ (2 * t + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (q + 1) ^ (2 * t + 2) := by ring
        _ ≤ (q + 1) ^ (2 * T + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc n < K * (q * ((q + 1) ^ tri t * (q + 1) ^ (2 * t + 1))) := ht_spec
      _ = K * (q * (q + 1) ^ (2 * t + 1)) * (q + 1) ^ tri t := by ring
      _ ≤ K * (q + 1) ^ (2 * T + 2) * (q + 1) ^ tri t := by gcongr

theorem transversal_numerics (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ q t : ℕ, 2 ≤ q ∧
    q * (q+1)^(tri t + t) ≤ n ∧
    c * n ≤ ((n / (q * (q+1)^(tri t + t)) : ℕ) : ℝ) * ((q * (q-1)^t * (q+1)^(tri t) : ℕ) : ℝ) ∧
    (n:ℝ) * Real.exp (-C * Real.sqrt (Real.log n * Real.log (Real.log n))) ≤ (((q+1)^(tri t) : ℕ) : ℝ) := by
  obtain ⟨K, hK3, hKc⟩ : ∃ K : ℕ, 3 ≤ K ∧ c * ((K:ℝ) + 1) ≤ (K:ℝ) - 2 := by
    refine ⟨⌈3 / (1 - c)⌉₊, ?_, ?_⟩
    · have h1 : (3:ℝ) < 3 / (1 - c) := by
        rw [lt_div_iff₀ (by linarith only [hc'])]; linarith only [hc]
      have h2 := Nat.le_ceil (3 / (1 - c))
      have : (3:ℝ) ≤ (⌈3 / (1 - c)⌉₊ : ℝ) := by linarith only [h1, h2]
      exact_mod_cast this
    · have h2 := Nat.le_ceil (3 / (1 - c))
      have h3 : 3 ≤ (⌈3 / (1 - c)⌉₊ : ℝ) * (1 - c) := by
        rwa [div_le_iff₀ (by linarith only [hc'])] at h2
      have e : (⌈3 / (1 - c)⌉₊ : ℝ) * (1 - c) + c * ((⌈3 / (1 - c)⌉₊ : ℝ) + 1) =
          (⌈3 / (1 - c)⌉₊ : ℝ) + c := by ring
      linarith only [h3, hc', e]
  have hKr : (3:ℝ) ≤ K := by exact_mod_cast hK3
  have hA0 : 0 ≤ Real.log (9 * ((K:ℝ) + 1)) := Real.log_nonneg (by linarith only [hKr])
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith only [hKr])
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = Real.log K + 8 * (Real.log (9 * ((K:ℝ) + 1)) + 1) := ⟨_, rfl⟩
  refine ⟨C, by rw [hCd]; positivity, ⌈Real.exp (3 + 18 * (K:ℝ) ^ 2)⌉₊ + 3, by omega, ?_⟩
  intro n hn
  have hnX : Real.exp (3 + 18 * (K:ℝ) ^ 2) ≤ n := by
    have h := Nat.le_ceil (Real.exp (3 + 18 * (K:ℝ) ^ 2))
    have h' : ((⌈Real.exp (3 + 18 * (K:ℝ) ^ 2)⌉₊ + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h'; linarith only [h, h']
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hnX
  have hxX : 3 + 18 * (K:ℝ) ^ 2 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hnX
  have hexpx : Real.exp (Real.log n) = n := Real.exp_log hn0
  generalize Real.log (n:ℝ) = x at hxX hexpx ⊢
  have hx3 : 3 ≤ x := by
    have : (0:ℝ) ≤ 18 * (K:ℝ) ^ 2 := by positivity
    linarith only [hxX, this]
  have hx0 : 0 < x := by linarith only [hx3]
  obtain ⟨hy1, hy2, hyx⟩ := tn_log_facts x hx3
  generalize hyd : Real.log x = y at hy1 hy2 hyx ⊢
  have hy0 : 0 < y := by linarith only [hy1]
  have hxy1 : 1 ≤ x / y := by rw [le_div_iff₀ hy0]; linarith only [hyx]
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt (x / y) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hsd ▸ Real.one_le_sqrt.mpr hxy1
  have hs2 : s ^ 2 * y = x := by
    rw [hsd, Real.sq_sqrt (by linarith only [hxy1])]
    field_simp
  obtain ⟨T, hTd⟩ : ∃ T : ℕ, T = ⌈2 * s⌉₊ := ⟨_, rfl⟩
  have hT1 : 2 * s ≤ T := hTd ▸ Nat.le_ceil _
  have hT2 : (T:ℝ) ≤ 3 * s := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * s by linarith only [hs1])
    rw [← hTd] at h; linarith only [h, hs1]
  have hT0 : 1 ≤ T := by
    have : (1:ℝ) ≤ T := by linarith only [hs1, hT1]
    exact_mod_cast this
  obtain ⟨hT4, hsx, hKq, hlog⟩ := tn_core K x y s T hKr hxX hy1 hy2 hs1 hs2 hT1 hT2 hyd.symm
  obtain ⟨q, hqd⟩ : ∃ q : ℕ, q = K * T ^ 2 := ⟨_, rfl⟩
  have hq : (q:ℝ) = K * (T:ℝ) ^ 2 := by rw [hqd]; push_cast; ring
  have hT2n : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
  have hT2pos : 1 ≤ T ^ 2 := le_trans hT0 hT2n
  have hq3 : 3 ≤ q := by
    rw [hqd]
    exact le_trans hK3 (Nat.le_mul_of_pos_right K hT2pos)
  have hqp : (0:ℝ) < (q:ℝ) + 1 := by positivity
  have hKqn : K * q ≤ n := by
    have : ((K * q : ℕ) : ℝ) ≤ n := by push_cast; rw [hq, ← hexpx]; exact hKq
    exact_mod_cast this
  have hPT : n < K * (q * (q + 1) ^ (tri (T + 1) + (T + 1))) := by
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = tri (T + 1) + (T + 1) := ⟨_, rfl⟩
    rw [← hE]
    have hE2 : (T:ℝ) ^ 2 ≤ 2 * E := by
      have h := tn_tri_two (T + 1)
      have h1 : T * T ≤ 2 * E := by
        have e : (T + 1) * (T + 1) = T * T + 2 * T + 1 := by ring
        omega
      have h2 : ((T * T : ℕ) : ℝ) ≤ ((2 * E : ℕ) : ℝ) := by exact_mod_cast h1
      have e2 : ((T * T : ℕ) : ℝ) = (T:ℝ) ^ 2 := by push_cast; ring
      have e3 : ((2 * E : ℕ) : ℝ) = 2 * (E:ℝ) := by push_cast; ring
      linarith only [h2, e2, e3]
    have hlog2 : y / 2 < Real.log ((q:ℝ) + 1) := by
      rw [← hyd, ← Real.log_sqrt hx0.le]
      exact Real.log_lt_log (Real.sqrt_pos.mpr hx0) (by rw [hq]; exact hsx)
    have hEpos : (0:ℝ) < E := by
      have : 0 < E := by omega
      exact_mod_cast this
    have hkey : x < (E:ℝ) * Real.log ((q:ℝ) + 1) := by
      have h1 : (E:ℝ) * (y / 2) < (E:ℝ) * Real.log ((q:ℝ) + 1) := mul_lt_mul_of_pos_left hlog2 hEpos
      have h2 : (T:ℝ) ^ 2 * y ≤ 2 * (E:ℝ) * y := mul_le_mul_of_nonneg_right hE2 hy0.le
      linarith only [h1, h2, hT4]
    have hpow : (n:ℝ) < ((q:ℝ) + 1) ^ E := by
      rw [← hexpx, ← Real.exp_log hqp, ← Real.exp_nat_mul]
      exact Real.exp_lt_exp.mpr hkey
    have hq1 : 1 ≤ K * q := Nat.mul_pos (by omega) (by omega)
    have hmul : ((q + 1) ^ E : ℕ) ≤ K * (q * (q + 1) ^ E) := by
      rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ hq1
    have h' : (n:ℝ) < (((q + 1) ^ E : ℕ) : ℝ) := by push_cast; exact hpow
    have h'' : n < (q + 1) ^ E := by exact_mod_cast h'
    exact lt_of_lt_of_le h'' hmul
  have htq : T * K ≤ q := by
    rw [hqd, mul_comm]
    exact Nat.mul_le_mul_left K hT2n
  obtain ⟨t, h1, h2, h3⟩ := tn_nat_part c hc K T q n hK3 hKc htq (by omega) hKqn hPT
  refine ⟨q, t, by omega, h1, h2, ?_⟩
  have hw : Real.sqrt (x * y) = s * y := by
    rw [← hs2, show s ^ 2 * y * y = (s * y) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hw]
  have hn' : (n:ℝ) ≤ K * ((q:ℝ) + 1) ^ (2 * T + 2) * (((q + 1) ^ tri t : ℕ) : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr h3
    push_cast at h ⊢; exact h.le
  have hlq0 : 0 ≤ Real.log ((q:ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ q + 1 by omega))
  have hlq : Real.log ((q:ℝ) + 1) ≤ (Real.log (9 * ((K:ℝ) + 1)) + 1) * y := by rw [hq]; exact hlog
  have hTs : ((2 * T + 2 : ℕ) : ℝ) ≤ 8 * s := by push_cast; linarith only [hT2, hs1]
  have hsy : 1 ≤ s * y := by
    simpa using mul_le_mul hs1 hy1 zero_le_one (by linarith only [hs1])
  have hexpo : Real.log K + ((2 * T + 2 : ℕ) : ℝ) * Real.log ((q:ℝ) + 1) ≤ C * (s * y) := by
    have a1 : ((2 * T + 2 : ℕ) : ℝ) * Real.log ((q:ℝ) + 1) ≤
        8 * s * ((Real.log (9 * ((K:ℝ) + 1)) + 1) * y) :=
      mul_le_mul hTs hlq hlq0 (by positivity)
    have a2 : Real.log K ≤ Real.log K * (s * y) := le_mul_of_one_le_right hlogK.le hsy
    have e : C * (s * y) = Real.log K * (s * y) + 8 * s * ((Real.log (9 * ((K:ℝ) + 1)) + 1) * y) := by
      rw [hCd]; ring
    linarith only [a1, a2, e]
  have hbound : (K:ℝ) * ((q:ℝ) + 1) ^ (2 * T + 2) ≤ Real.exp (C * (s * y)) := by
    calc (K:ℝ) * ((q:ℝ) + 1) ^ (2 * T + 2)
        = Real.exp (Real.log K + ((2 * T + 2 : ℕ) : ℝ) * Real.log ((q:ℝ) + 1)) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hqp]
      _ ≤ Real.exp (C * (s * y)) := Real.exp_le_exp.mpr hexpo
  calc (n:ℝ) * Real.exp (-C * (s * y))
      ≤ (K * ((q:ℝ) + 1) ^ (2 * T + 2) * (((q + 1) ^ tri t : ℕ) : ℝ)) * Real.exp (-C * (s * y)) :=
        mul_le_mul_of_nonneg_right hn' (Real.exp_pos _).le
    _ ≤ (Real.exp (C * (s * y)) * (((q + 1) ^ tri t : ℕ) : ℝ)) * Real.exp (-C * (s * y)) := by
        gcongr
    _ = (((q + 1) ^ tri t : ℕ) : ℝ) := by
        rw [neg_mul, Real.exp_neg]; field_simp

namespace Opus1ba

/-- `G` has every maximal independent set of size `≥ i`, and every set of fewer than
`D` vertices misses some maximal independent set. -/
def Good {V : Type} (G : SimpleGraph V) (i D : ℕ) : Prop :=
  (∀ S : Finset V, MaximalIndependent G S → i ≤ S.card) ∧
  (∀ T : Finset V, T.card < D → ∃ S, MaximalIndependent G S ∧ Disjoint S T)

theorem good_mono {V : Type} {G : SimpleGraph V} {i D i' D' : ℕ} (h : Good G i D)
    (hi : i' ≤ i) (hD : D' ≤ D) : Good G i' D' :=
  ⟨fun S hS => le_trans hi (h.1 S hS), fun T hT => h.2 T (lt_of_lt_of_le hT hD)⟩

/-- Base: the empty graph. -/
theorem good_bot (L : ℕ) : Good (⊥ : SimpleGraph (Fin L)) L 1 := by
  classical
  have hmis : ∀ S : Finset (Fin L), MaximalIndependent (⊥ : SimpleGraph (Fin L)) S →
      S = Finset.univ := by
    intro S hS
    ext u
    simp only [Finset.mem_univ, iff_true]
    by_contra hu
    obtain ⟨v, _, hv⟩ := hS.2 u hu
    exact hv
  have huniv : MaximalIndependent (⊥ : SimpleGraph (Fin L)) Finset.univ :=
    ⟨fun _ _ _ _ h => h, fun u hu => absurd (Finset.mem_univ u) hu⟩
  refine ⟨fun S hS => by rw [hmis S hS]; simp, fun T hT => ?_⟩
  have : T = ∅ := Finset.card_eq_zero.1 (by omega)
  subst this
  exact ⟨_, huniv, Finset.disjoint_empty_right _⟩

/-- Pulling back along a surjection with large fibres (twin blow-up / relabelling). -/
theorem good_comap {V W : Type} [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) (π : W → V) (k i D : ℕ) (hk : 1 ≤ k)
    (hfib : ∀ v, k ≤ (Finset.univ.filter (fun w => π w = v)).card)
    (hG : Good G i D) : Good (G.comap π) (k * i) D := by
  classical
  have hsurj : ∀ v, ∃ w, π w = v := by
    intro v
    have h := hfib v
    have hne : (Finset.univ.filter (fun w => π w = v)).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, (Finset.mem_filter.1 hw).2⟩
  -- preimage of an MIS is an MIS
  have hpre : ∀ S' : Finset V, MaximalIndependent G S' →
      MaximalIndependent (G.comap π) (Finset.univ.filter (fun w => π w ∈ S')) := by
    intro S' hS'
    constructor
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hS'.1 _ ha _ hb hab
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨v, hv, hadj⟩ := hS'.2 _ hw
      obtain ⟨s, rfl⟩ := hsurj v
      exact ⟨s, by simpa using hv, hadj⟩
  refine ⟨fun S hS => ?_, fun T hT => ?_⟩
  · set S' := S.image π with hS'def
    have hS'mis : MaximalIndependent G S' := by
      constructor
      · intro u hu v hv huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
        exact hS.1 _ ha _ hb huv
      · intro v hv
        obtain ⟨w, rfl⟩ := hsurj v
        have hw : w ∉ S := fun h => hv (Finset.mem_image_of_mem _ h)
        obtain ⟨s, hs, hadj⟩ := hS.2 _ hw
        exact ⟨π s, Finset.mem_image_of_mem _ hs, hadj⟩
    have hsub : Finset.univ.filter (fun w => π w ∈ S') ⊆ S := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨s, hs, hsw⟩ := Finset.mem_image.1 hw
      by_contra hwS
      obtain ⟨s', hs', hadj⟩ := hS.2 _ hwS
      have : G.Adj (π s) (π s') := by rw [hsw]; exact hadj
      exact hS.1 _ hs _ hs' this
    have hcard : (Finset.univ.filter (fun w => π w ∈ S')).card =
        ∑ v ∈ S', (Finset.univ.filter (fun w => π w = v)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S')]
      · apply Finset.sum_congr rfl
        intro v hv
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hv, h⟩
      · intro w hw
        simpa using hw
    calc k * i ≤ k * S'.card := Nat.mul_le_mul_left _ (hG.1 _ hS'mis)
      _ = ∑ v ∈ S', k := by simp [mul_comm]
      _ ≤ ∑ v ∈ S', (Finset.univ.filter (fun w => π w = v)).card :=
          Finset.sum_le_sum (fun v _ => hfib v)
      _ = _ := hcard.symm
      _ ≤ S.card := Finset.card_le_card hsub
  · have hT' : (T.image π).card < D := lt_of_le_of_lt Finset.card_image_le hT
    obtain ⟨S', hS', hdisj⟩ := hG.2 _ hT'
    refine ⟨_, hpre S' hS', ?_⟩
    rw [Finset.disjoint_left]
    intro w hw hwT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.disjoint_left.1 hdisj hw (Finset.mem_image_of_mem _ hwT)

/-! ### The recursive step -/

def stepAdj {L : ℕ} (F : SimpleGraph (Fin L)) (m r D : ℕ) :
    Fin m × (Fin r × Fin D ⊕ Fin L) → Fin m × (Fin r × Fin D ⊕ Fin L) → Prop
  | (l, Sum.inl p), (l', Sum.inl p') => (l = l' ∨ p.1 = p'.1) ∧ (l, p) ≠ (l', p')
  | (l, Sum.inl _), (l', Sum.inr _) => l = l'
  | (l, Sum.inr _), (l', Sum.inl _) => l = l'
  | (l, Sum.inr x), (l', Sum.inr y) => l = l' ∧ F.Adj x y

def stepGraph {L : ℕ} (F : SimpleGraph (Fin L)) (m r D : ℕ) :
    SimpleGraph (Fin m × (Fin r × Fin D ⊕ Fin L)) where
  Adj := stepAdj F m r D
  symm := by
    constructor
    rintro ⟨l, p | x⟩ ⟨l', p' | y⟩ h <;> simp only [stepAdj] at h ⊢
    · exact ⟨h.1.imp Eq.symm Eq.symm, fun e => h.2 e.symm⟩
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro ⟨l, p | x⟩ h <;> simp only [stepAdj] at h
    · exact h.2 rfl
    · exact F.ne_of_adj h.2 rfl

section
variable {L : ℕ} (F : SimpleGraph (Fin L)) (m r D : ℕ)

@[simp] theorem adj_ll (l l' : Fin m) (p p' : Fin r × Fin D) :
    (stepGraph F m r D).Adj (l, Sum.inl p) (l', Sum.inl p') ↔
      (l = l' ∨ p.1 = p'.1) ∧ (l, p) ≠ (l', p') := Iff.rfl
@[simp] theorem adj_lr (l l' : Fin m) (p : Fin r × Fin D) (y : Fin L) :
    (stepGraph F m r D).Adj (l, Sum.inl p) (l', Sum.inr y) ↔ l = l' := Iff.rfl
@[simp] theorem adj_rl (l l' : Fin m) (x : Fin L) (p : Fin r × Fin D) :
    (stepGraph F m r D).Adj (l, Sum.inr x) (l', Sum.inl p) ↔ l = l' := Iff.rfl
@[simp] theorem adj_rr (l l' : Fin m) (x y : Fin L) :
    (stepGraph F m r D).Adj (l, Sum.inr x) (l', Sum.inr y) ↔ l = l' ∧ F.Adj x y := Iff.rfl
end

theorem step_mis {L : ℕ} (F : SimpleGraph (Fin L)) (i m r D : ℕ)
    (hF : ∀ S : Finset (Fin L), MaximalIndependent F S → i ≤ S.card)
    (S : Finset (Fin m × (Fin r × Fin D ⊕ Fin L)))
    (hS : MaximalIndependent (stepGraph F m r D) S) : (m - r) * i ≤ S.card := by
  classical
  set Sinl : Finset (Fin m × Fin r) :=
    Finset.univ.filter (fun p => ∃ k, (p.1, Sum.inl (p.2, k)) ∈ S) with hSinl
  set U : Finset (Fin m) := Sinl.image Prod.fst with hU
  have hUcard : U.card ≤ r := by
    have h1 : U.card ≤ Sinl.card := Finset.card_image_le
    have h2 : Sinl.card = (Sinl.image Prod.snd).card := by
      rw [Finset.card_image_of_injOn]
      rintro ⟨l, j⟩ hlj ⟨l', j'⟩ hlj' hjj
      simp only [hSinl, Finset.coe_filter, Finset.mem_univ, true_and] at hlj hlj'
      simp only at hjj
      obtain ⟨k, hk⟩ := hlj
      obtain ⟨k', hk'⟩ := hlj'
      subst hjj
      by_contra hne
      have hll : l ≠ l' := fun h => hne (by rw [h])
      exact hS.1 _ hk _ hk' ⟨Or.inr rfl, fun h => hll (congrArg Prod.fst h)⟩
    have h3 : (Sinl.image Prod.snd).card ≤ r := by
      calc _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
        _ = r := by simp
    omega
  have hlow : ∀ l, l ∉ U → i ≤ (Finset.univ.filter (fun x => (l, Sum.inr x) ∈ S)).card := by
    intro l hl
    apply hF
    constructor
    · intro u hu v hv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hS.1 _ hu _ hv ⟨rfl, huv⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨w, hw, hadj⟩ := hS.2 _ hu
      rcases w with ⟨l', p | y⟩
      · exfalso
        apply hl
        have hll : l = l' := hadj
        subst hll
        have hmem : (l, p.1) ∈ Sinl := by
          rw [hSinl, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, p.2, hw⟩
        rw [hU]
        exact Finset.mem_image.2 ⟨_, hmem, rfl⟩
      · rw [adj_rr] at hadj
        obtain ⟨rfl, hxy⟩ := hadj
        exact ⟨y, by simpa using hw, hxy⟩
  have hcount : ∑ l, (Finset.univ.filter (fun x => (l, Sum.inr x) ∈ S)).card ≤ S.card := by
    have : ∑ l, (Finset.univ.filter (fun x => (l, Sum.inr x) ∈ S)).card =
        (Finset.univ.filter (fun p : Fin m × Fin L => (p.1, Sum.inr p.2) ∈ S)).card := by
      simp only [Finset.card_filter]
      rw [Fintype.sum_prod_type]
    rw [this]
    apply Finset.card_le_card_of_injOn (fun p => (p.1, Sum.inr p.2))
    · intro p hp
      simpa using hp
    · intro p _ p' _ h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2
  have hsum : (m - r) * i ≤ ∑ l, (Finset.univ.filter (fun x => (l, Sum.inr x) ∈ S)).card := by
    calc (m - r) * i ≤ Uᶜ.card * i := by
          apply Nat.mul_le_mul_right
          rw [Finset.card_compl]
          simp only [Fintype.card_fin]
          omega
      _ = ∑ l ∈ Uᶜ, i := by simp
      _ ≤ ∑ l ∈ Uᶜ, (Finset.univ.filter (fun x => (l, Sum.inr x) ∈ S)).card :=
          Finset.sum_le_sum (fun l hl => hlow l (Finset.mem_compl.1 hl))
      _ ≤ ∑ l, (Finset.univ.filter (fun x => (l, Sum.inr x) ∈ S)).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem greedy {α : Type} [DecidableEq α] (r : ℕ) (Bl : Finset (α × ℕ)) :
    ∀ Mk : Finset α, Mk.card + Bl.card ≤ r →
      ∃ σ : α → ℕ, (∀ l ∈ Mk, σ l < r ∧ (l, σ l) ∉ Bl) ∧ Set.InjOn σ Mk := by
  intro Mk
  induction Mk using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a s ha ih =>
    intro hcard
    rw [Finset.card_insert_of_notMem ha] at hcard
    obtain ⟨σ, hσ, hinj⟩ := ih (by omega)
    have hlt : (s.image σ ∪ (Bl.filter (fun p => p.1 = a)).image Prod.snd).card <
        (Finset.range r).card := by
      calc _ ≤ (s.image σ).card + ((Bl.filter (fun p => p.1 = a)).image Prod.snd).card :=
            Finset.card_union_le _ _
        _ ≤ s.card + Bl.card := Nat.add_le_add Finset.card_image_le
            (le_trans Finset.card_image_le (Finset.card_filter_le _ _))
        _ < r := by omega
        _ = _ := (Finset.card_range r).symm
    obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_union, not_or] at hjn
    refine ⟨Function.update σ a j, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simp only [Function.update_self]
        refine ⟨Finset.mem_range.1 hj, fun h => hjn.2 ?_⟩
        exact Finset.mem_image.2 ⟨(l, j), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩
      · have hla : l ≠ a := fun h => ha (h ▸ hl)
        simp only [Function.update_of_ne hla]
        exact hσ l hl
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · have hya : y ≠ x := fun h => ha (h ▸ hy)
        simp only [Function.update_self, Function.update_of_ne hya] at hxy
        exact absurd (Finset.mem_image.2 ⟨y, hy, hxy.symm⟩) hjn.1
      · have hxa : x ≠ y := fun h => ha (h ▸ hx)
        simp only [Function.update_self, Function.update_of_ne hxa] at hxy
        exact absurd (Finset.mem_image.2 ⟨x, hx, hxy⟩) hjn.1
      · have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have hya : y ≠ a := fun h => ha (h ▸ hy)
        simp only [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
        exact hinj hx hy hxy

theorem step_trans {L : ℕ} (F : SimpleGraph (Fin L)) (i D m r : ℕ) (hi : 1 ≤ i)
    (hF : Good F i D) (T : Finset (Fin m × (Fin r × Fin D ⊕ Fin L)))
    (hT : T.card < (r+1) * D) :
    ∃ S, MaximalIndependent (stepGraph F m r D) S ∧ Disjoint S T := by
  classical
  let Tl : Fin m → Finset (Fin L) := fun l => Finset.univ.filter (fun x => (l, Sum.inr x) ∈ T)
  let Mk : Finset (Fin m) :=
    Finset.univ.filter (fun l => ¬ ∃ S, MaximalIndependent F S ∧ Disjoint S (Tl l))
  let Bl : Finset (Fin m × Fin r) :=
    Finset.univ.filter (fun p => ∀ k : Fin D, (p.1, Sum.inl (p.2, k)) ∈ T)
  have hMkD : ∀ l ∈ Mk, D ≤ (Tl l).card := by
    intro l hl
    by_contra h
    simp only [Mk, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact hl (hF.2 _ (by omega))
  have hcount : Mk.card * D + Bl.card * D ≤ T.card := by
    have hA : Mk.card * D ≤ (T.filter (fun v => v.2.isRight)).card := by
      calc Mk.card * D = ∑ l ∈ Mk, D := by simp
        _ ≤ ∑ l ∈ Mk, (Tl l).card := Finset.sum_le_sum hMkD
        _ ≤ ∑ l, (Tl l).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = (Finset.univ.filter (fun p : Fin m × Fin L => (p.1, Sum.inr p.2) ∈ T)).card := by
            simp only [Tl, Finset.card_filter]
            rw [Fintype.sum_prod_type]
        _ ≤ _ := by
            apply Finset.card_le_card_of_injOn (fun p => (p.1, Sum.inr p.2))
            · intro p hp
              simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
              simp only [Finset.coe_filter]
              exact ⟨hp, rfl⟩
            · intro p _ p' _ h
              simp only [Prod.mk.injEq, Sum.inr.injEq] at h
              exact Prod.ext h.1 h.2
    have hB : Bl.card * D ≤ (T.filter (fun v => ¬ v.2.isRight)).card := by
      calc Bl.card * D = (Bl ×ˢ (Finset.univ : Finset (Fin D))).card := by simp
        _ ≤ _ := by
            apply Finset.card_le_card_of_injOn (fun p => (p.1.1, Sum.inl (p.1.2, p.2)))
            · intro p hp
              simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Bl,
                Finset.mem_filter, Finset.mem_univ, true_and] at hp
              simp only [Finset.coe_filter]
              exact ⟨hp.1 p.2, by simp⟩
            · intro p _ p' _ h
              simp only [Prod.mk.injEq, Sum.inl.injEq] at h
              exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
    have := Finset.card_filter_add_card_filter_not (s := T) (fun v => v.2.isRight)
    omega
  have hMB : Mk.card + Bl.card ≤ r := by
    have h1 : (Mk.card + Bl.card) * D < (r+1) * D := by rw [add_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  obtain ⟨σ, hσ, hinj⟩ := greedy r (Bl.image (fun p => (p.1, p.2.val))) Mk
    (by have := Finset.card_image_le (s := Bl) (f := fun p => (p.1, p.2.val)); omega)
  have hex : ∀ l ∈ Mk, ∃ p : Fin r × Fin D, p.1.val = σ l ∧ (l, Sum.inl p) ∉ T := by
    intro l hl
    obtain ⟨hlt, hnb⟩ := hσ l hl
    have hnb' : (l, (⟨σ l, hlt⟩ : Fin r)) ∉ Bl := by
      intro h
      exact hnb (Finset.mem_image.2 ⟨_, h, rfl⟩)
    simp only [Bl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnb'
    obtain ⟨k, hk⟩ := hnb'
    exact ⟨(⟨σ l, hlt⟩, k), rfl, hk⟩
  let w : Fin m → Option (Fin r × Fin D) := fun l =>
    if h : l ∈ Mk then some (Classical.choose (hex l h)) else none
  have hw_some : ∀ l ∈ Mk, ∃ p, w l = some p ∧ p.1.val = σ l ∧ (l, Sum.inl p) ∉ T := by
    intro l hl
    exact ⟨_, by simp [w, hl], (Classical.choose_spec (hex l hl)).1,
      (Classical.choose_spec (hex l hl)).2⟩
  have hw_mem : ∀ l p, w l = some p → l ∈ Mk := by
    intro l p h
    by_contra hl
    simp [w, hl] at h
  have hunm : ∀ l, l ∉ Mk → ∃ S, MaximalIndependent F S ∧ Disjoint S (Tl l) := by
    intro l hl
    simp only [Mk, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
    exact hl
  let Sf : Fin m → Finset (Fin L) := fun l =>
    if h : l ∉ Mk then Classical.choose (hunm l h) else ∅
  have hSf : ∀ l, l ∉ Mk → MaximalIndependent F (Sf l) ∧ Disjoint (Sf l) (Tl l) := by
    intro l hl
    simp only [Sf, hl, not_false_eq_true, dite_true]
    exact Classical.choose_spec (hunm l hl)
  have hSf_ne : ∀ l, l ∉ Mk → ∃ x, x ∈ Sf l := by
    intro l hl
    have := hF.1 _ (hSf l hl).1
    exact Finset.card_pos.1 (by omega)
  let memS : Fin m × (Fin r × Fin D ⊕ Fin L) → Prop := fun v =>
    match v with
    | (l, Sum.inl p) => w l = some p
    | (l, Sum.inr x) => l ∉ Mk ∧ x ∈ Sf l
  let S := Finset.univ.filter memS
  have hS_inl : ∀ l p, (l, Sum.inl p) ∈ S ↔ w l = some p := by
    intro l p
    simp [S, memS]
  have hS_inr : ∀ l x, (l, Sum.inr x) ∈ S ↔ l ∉ Mk ∧ x ∈ Sf l := by
    intro l x
    simp [S, memS]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨l, p | x⟩ hu ⟨l', p' | y⟩ hv hadj
    · rw [hS_inl] at hu hv
      rw [adj_ll] at hadj
      apply hadj.2
      have hl := hw_mem _ _ hu
      have hl' := hw_mem _ _ hv
      have hll : l = l' := by
        rcases hadj.1 with h | h
        · exact h
        · obtain ⟨p1, hp1, hp1σ, -⟩ := hw_some l hl
          obtain ⟨p2, hp2, hp2σ, -⟩ := hw_some l' hl'
          rw [hu] at hp1
          rw [hv] at hp2
          obtain rfl := Option.some.inj hp1
          obtain rfl := Option.some.inj hp2
          apply hinj hl hl'
          rw [← hp1σ, ← hp2σ, h]
      subst hll
      rw [hu] at hv
      obtain rfl := Option.some.inj hv
      rfl
    · rw [hS_inl] at hu
      rw [hS_inr] at hv
      rw [adj_lr] at hadj
      subst hadj
      exact hv.1 (hw_mem _ _ hu)
    · rw [hS_inr] at hu
      rw [hS_inl] at hv
      rw [adj_rl] at hadj
      subst hadj
      exact hu.1 (hw_mem _ _ hv)
    · rw [hS_inr] at hu hv
      rw [adj_rr] at hadj
      obtain ⟨rfl, hxy⟩ := hadj
      exact (hSf l hu.1).1.1 _ hu.2 _ hv.2 hxy
  · rintro ⟨l, p | x⟩ hv
    · rw [hS_inl] at hv
      by_cases hl : l ∈ Mk
      · obtain ⟨p1, hp1, -, -⟩ := hw_some l hl
        refine ⟨(l, Sum.inl p1), (hS_inl _ _).2 hp1, ?_⟩
        rw [adj_ll]
        refine ⟨Or.inl rfl, ?_⟩
        intro h
        simp only [Prod.mk.injEq, true_and] at h
        exact hv (h ▸ hp1)
      · obtain ⟨x, hx⟩ := hSf_ne l hl
        exact ⟨(l, Sum.inr x), (hS_inr _ _).2 ⟨hl, hx⟩, by rw [adj_lr]⟩
    · rw [hS_inr] at hv
      by_cases hl : l ∈ Mk
      · obtain ⟨p1, hp1, -, -⟩ := hw_some l hl
        exact ⟨(l, Sum.inl p1), (hS_inl _ _).2 hp1, by rw [adj_rl]⟩
      · have hx : x ∉ Sf l := fun h => hv ⟨hl, h⟩
        obtain ⟨y, hy, hxy⟩ := (hSf l hl).1.2 x hx
        exact ⟨(l, Sum.inr y), (hS_inr _ _).2 ⟨hl, hy⟩, by rw [adj_rr]; exact ⟨rfl, hxy⟩⟩
  · rw [Finset.disjoint_left]
    rintro ⟨l, p | x⟩ hv hvT
    · rw [hS_inl] at hv
      obtain ⟨p1, hp1, -, hT1⟩ := hw_some l (hw_mem _ _ hv)
      rw [hv] at hp1
      obtain rfl := Option.some.inj hp1
      exact hT1 hvT
    · rw [hS_inr] at hv
      have hxT : x ∈ Tl l := by simp only [Tl, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvT
      exact Finset.disjoint_left.1 (hSf l hv.1).2 hv.2 hxT

theorem good_step {L : ℕ} (F : SimpleGraph (Fin L)) (i D m r : ℕ) (hi : 1 ≤ i)
    (hF : Good F i D) : Good (stepGraph F m r D) ((m - r) * i) ((r+1) * D) :=
  ⟨fun S hS => step_mis F i m r D hF.1 S hS, fun T hT => step_trans F i D m r hi hF T hT⟩

def P (L i D : ℕ) : Prop := ∃ G : SimpleGraph (Fin L), Good G i D

theorem P_step {L i D : ℕ} (m r : ℕ) (hi : 1 ≤ i) (h : P L i D) :
    P (m * (r * D + L)) ((m - r) * i) ((r+1) * D) := by
  classical
  obtain ⟨F, hF⟩ := h
  have hcard : Fintype.card (Fin m × (Fin r × Fin D ⊕ Fin L)) = m * (r * D + L) := by
    simp [Fintype.card_prod, Fintype.card_sum]
  let e : Fin (m * (r * D + L)) ≃ (Fin m × (Fin r × Fin D ⊕ Fin L)) :=
    Fintype.equivOfCardEq (by rw [hcard]; simp)
  refine ⟨(stepGraph F m r D).comap e, ?_⟩
  have := good_comap (stepGraph F m r D) e 1 ((m - r) * i) ((r+1) * D) le_rfl (fun v => by
    have : (Finset.univ.filter (fun w => e w = v)) = {e.symm v} := by
      ext w
      simp [Equiv.eq_symm_apply]
    rw [this]; simp) (good_step F i D m r hi hF)
  simpa using this

theorem chain (q : ℕ) (hq : 2 ≤ q) : ∀ t,
    P (q * (q+1)^(tri t + t)) (q * (q-1)^t * (q+1)^(tri t)) ((q+1)^(tri t)) := by
  intro t
  induction t with
  | zero =>
    have h : P q q 1 := ⟨⊥, good_bot q⟩
    simpa [tri] using h
  | succ t ih =>
    have hi : 1 ≤ q * (q-1)^t * (q+1)^(tri t) := by
      have h1 : 0 < q - 1 := by omega
      have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < q) (pow_pos h1 t)) (pow_pos (by omega : 0 < q+1) (tri t))
      omega
    have h := P_step (q * (q+1)^t) ((q+1)^t) hi ih
    have eL : q * (q + 1) ^ t * ((q + 1) ^ t * (q + 1) ^ tri t + q * (q + 1) ^ (tri t + t)) =
        q * (q+1)^(tri (t+1) + (t+1)) := by
      simp only [tri]
      rw [show tri t + t + (t + 1) = tri t + t + t + 1 by ring]
      simp only [pow_add, pow_one]
      ring
    have ei : (q * (q + 1) ^ t - (q + 1) ^ t) * (q * (q - 1) ^ t * (q + 1) ^ tri t) =
        q * (q-1)^(t+1) * (q+1)^(tri (t+1)) := by
      have : q * (q + 1) ^ t - (q + 1) ^ t = (q - 1) * (q+1)^t := by
        rw [Nat.sub_mul, one_mul]
      rw [this]
      simp only [tri, pow_add, pow_succ]
      ring
    rw [eL, ei] at h
    obtain ⟨G, hG⟩ := h
    refine ⟨G, good_mono hG le_rfl ?_⟩
    simp only [tri, pow_add]
    nlinarith [Nat.zero_le ((q+1)^t * (q+1)^tri t), Nat.zero_le ((q+1)^tri t)]

theorem fiber_bound (n L : ℕ) (hL : 0 < L) (v : Fin L) :
    n / L ≤ (Finset.univ.filter
      (fun x : Fin n => (⟨x.val % L, Nat.mod_lt _ hL⟩ : Fin L) = v)).card := by
  classical
  have hmap : ∀ a : Fin (n / L), v.val + a.val * L < n := by
    intro a
    have h1 : (a.val + 1) * L ≤ n :=
      le_trans (Nat.mul_le_mul_right _ a.isLt) (Nat.div_mul_le_self n L)
    rw [add_mul, one_mul] at h1
    have := v.isLt
    omega
  calc n / L = (Finset.univ : Finset (Fin (n / L))).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun a => (⟨v.val + a.val * L, hmap a⟩ : Fin n))
      · intro a _
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        apply Fin.ext
        simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      · intro a _ b _ hab
        simp only [Fin.mk.injEq, add_right_inj] at hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hL hab)


end Opus1ba

open Opus1ba in
theorem solution (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n),
        (∀ S : Finset (Fin n), MaximalIndependent G S → c*n ≤ (S.card : ℝ)) ∧
        ∀ T : Finset (Fin n), Transversal G 0 T →
          (n : ℝ)*Real.exp (-C*Real.sqrt (Real.log n*Real.log (Real.log n))) ≤ (T.card : ℝ) := by
  classical
  obtain ⟨C, hC, N, hN, h⟩ := transversal_numerics c hc hc'
  refine ⟨C, hC, N, hN, fun n hn => ?_⟩
  obtain ⟨q, t, hq, hLn, hci, hD⟩ := h n hn
  obtain ⟨G, hG⟩ := chain q hq t
  have hLpos : 0 < q * (q+1)^(tri t + t) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hk : 1 ≤ n / (q * (q+1)^(tri t + t)) := Nat.div_pos hLn hLpos
  let π : Fin n → Fin (q * (q+1)^(tri t + t)) := fun x =>
    ⟨x.val % (q * (q+1)^(tri t + t)), Nat.mod_lt _ hLpos⟩
  have hG' := good_comap G π _ _ _ hk (fiber_bound n _ hLpos) hG
  refine ⟨G.comap π, fun S hS => ?_, fun T hT => ?_⟩
  · have h1 := hG'.1 S hS
    calc c * n ≤ _ := hci
      _ = (((n / (q * (q+1)^(tri t + t))) * (q * (q-1)^t * (q+1)^(tri t)) : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ S.card := by exact_mod_cast h1
  · have h2 : (q+1)^(tri t) ≤ T.card := by
      by_contra hlt
      obtain ⟨S, hS, hdisj⟩ := hG'.2 T (not_le.1 hlt)
      obtain ⟨u, huT, huS⟩ := hT S hS (Nat.cast_nonneg _)
      exact Finset.disjoint_left.1 hdisj huS huT
    calc _ ≤ (((q+1)^(tri t) : ℕ) : ℝ) := hD
      _ ≤ T.card := by exact_mod_cast h2
