-- Prove2me | solution 1 for SetMultCost.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:36:55.445616+00:00
-- url     : https://prove2.me/submissions/933f1207-1631-4381-93b7-61e655229645

import Mathlib
import Definitions.hex_09.hex_66.Def_SetMultCost_cfDen

section
namespace SetMultCost
namespace Dev.L53

theorem den_mono (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∀ k, 1 ≤ cfDen a k ∧ cfDen a k ≤ cfDen a (k + 1) := by
  intro k
  induction k with
  | zero => have := ha 1 le_rfl; simp [cfDen]; omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := ha (k + 2) (by omega)
    refine ⟨by omega, ?_⟩
    show cfDen a (k+1) ≤ a (k+2) * cfDen a (k+1) + cfDen a k
    nlinarith

theorem det (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 1) * cfDen a k - cfNum a k * cfDen a (k + 1) = (-1) ^ k := by
  induction k with
  | zero => simp [cfNum, cfDen]
  | succ k ih =>
    show (a (k+2) * cfNum a (k + 1) + cfNum a k) * cfDen a (k+1) -
      cfNum a (k+1) * (a (k+2) * cfDen a (k + 1) + cfDen a k) = (-1) ^ (k+1)
    rw [pow_succ]; linarith

theorem det2 (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 2) * cfDen a k - cfNum a k * cfDen a (k + 2) = (-1) ^ k * a (k + 2) := by
  have := det a k
  show (a (k+2) * cfNum a (k + 1) + cfNum a k) * cfDen a k -
      cfNum a k * (a (k+2) * cfDen a (k + 1) + cfDen a k) = _
  linear_combination (a (k+2)) * this

theorem E_rec (a : ℕ → ℤ) (α : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) =
      a (k + 2) * ((-1 : ℝ) ^ (k + 1) * ((cfDen a (k + 1) : ℝ) * α - cfNum a (k + 1))) +
      (-1 : ℝ) ^ (k + 2) * ((cfDen a (k + 2) : ℝ) * α - cfNum a (k + 2)) := by
  have h1 : cfDen a (k+2) = a (k+2) * cfDen a (k+1) + cfDen a k := rfl
  have h2 : cfNum a (k+2) = a (k+2) * cfNum a (k+1) + cfNum a k := rfl
  rw [h1, h2]; push_cast
  ring

theorem ratio (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (cfNum a (k + 2) : ℝ) / cfDen a (k + 2) - (cfNum a k : ℝ) / cfDen a k =
      (-1 : ℝ) ^ k * a (k + 2) / ((cfDen a k : ℝ) * cfDen a (k + 2)) := by
  have h0 : (0 : ℝ) < cfDen a k := by exact_mod_cast (den_mono a ha k).1
  have h2 : (0 : ℝ) < cfDen a (k+2) := by exact_mod_cast (den_mono a ha (k+2)).1
  have := congrArg (fun x : ℤ => (x : ℝ)) (det2 a k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  field_simp
  linarith

theorem E_pos (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (k : ℕ) :
    0 < (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) := by
  obtain ⟨ha, hl⟩ := h
  have hq : ∀ n, (0 : ℝ) < cfDen a n := fun n => by exact_mod_cast (den_mono a ha n).1
  have hap : ∀ n, (1 : ℝ) ≤ a (n+2) := fun n => by exact_mod_cast ha (n+2) (by omega)
  have key : ∀ j, (cfNum a (2*j) : ℝ) / cfDen a (2*j) < (cfNum a (2*(j+1)) : ℝ) / cfDen a (2*(j+1)) := by
    intro j
    have := ratio a ha (2*j)
    have e : 2*(j+1) = 2*j+2 := by ring
    rw [e]
    have h3 : (0:ℝ) < (-1 : ℝ) ^ (2*j) * a (2*j + 2) / ((cfDen a (2*j) : ℝ) * cfDen a (2*j + 2)) := by
      rw [Even.neg_one_pow (by simp)]
      have := hq (2*j); have := hq (2*j+2); have := hap (2*j)
      positivity
    linarith
  have key' : ∀ j, (cfNum a (2*j+1+2) : ℝ) / cfDen a (2*j+1+2) < (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1) := by
    intro j
    have := ratio a ha (2*j+1)
    have h3 : (-1 : ℝ) ^ (2*j+1) * a (2*j+1 + 2) / ((cfDen a (2*j+1) : ℝ) * cfDen a (2*j+1 + 2)) < 0 := by
      rw [Odd.neg_one_pow (by simp)]
      have := hq (2*j+1); have := hq (2*j+1+2); have := hap (2*j+1)
      rw [neg_one_mul, neg_div]
      rw [neg_lt_zero]; positivity
    linarith
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hm : Monotone (fun j => (cfNum a (2*j) : ℝ) / cfDen a (2*j)) :=
      monotone_nat_of_le_succ (fun j => (key j).le)
    have ht : Filter.Tendsto (fun j => (cfNum a (2*j) : ℝ) / cfDen a (2*j)) Filter.atTop (nhds α) :=
      hl.comp (Filter.tendsto_atTop_mono (fun j => (by omega : j ≤ 2*j)) Filter.tendsto_id)
    have h1 := hm.ge_of_tendsto ht (j+1)
    have h2 := key j
    have : (cfNum a (2*j) : ℝ) / cfDen a (2*j) < α := lt_of_lt_of_le h2 h1
    rw [div_lt_iff₀ (hq _)] at this
    rw [Even.neg_one_pow (by simp)]; linarith
  · have hm : Antitone (fun j => (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1)) :=
      antitone_nat_of_succ_le (fun j => by
        have := key' j
        have e : 2*(j+1)+1 = 2*j+1+2 := by ring
        simp only [e]; exact this.le)
    have ht : Filter.Tendsto (fun j => (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1)) Filter.atTop (nhds α) :=
      hl.comp (Filter.tendsto_atTop_mono (fun j => (by omega : j ≤ 2*j+1)) Filter.tendsto_id)
    have h1 := hm.le_of_tendsto ht (j+1)
    have h2 := key' j
    have e : 2*(j+1)+1 = 2*j+1+2 := by ring
    have h1' : α ≤ (cfNum a (2*j+1+2) : ℝ) / cfDen a (2*j+1+2) := by
      simpa only [e] using h1
    have : α < (cfNum a (2*j+1) : ℝ) / cfDen a (2*j+1) := lt_of_le_of_lt h1' h2
    rw [lt_div_iff₀ (hq _)] at this
    rw [Odd.neg_one_pow (by simp)]; linarith

/-- E_k >= E_{k+1}, in the sharper form E_k = a E_{k+1} + E_{k+2}. -/
theorem E_dec (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (k : ℕ) :
    (-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1)) ≤
      (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k) := by
  have h1 := E_rec a α k
  have h2 := E_pos a α h (k+1)
  have h3 := E_pos a α h (k+2)
  have hap : (1 : ℝ) ≤ a (k+2) := by exact_mod_cast h.1 (k+2) (by omega)
  nlinarith

/-- q_{k+1} E_k + q_k E_{k+1} = 1 -/
theorem E_det (a : ℕ → ℤ) (α : ℝ) (k : ℕ) :
    (cfDen a (k+1) : ℝ) * ((-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k)) +
    (cfDen a k : ℝ) * ((-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1))) = 1 := by
  have := congrArg (fun x : ℤ => (x : ℝ)) (det a k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  have hs : ((-1:ℝ)^k) * ((-1:ℝ)^k) = 1 := by rw [← mul_pow]; simp
  rw [pow_succ]
  generalize (-1:ℝ)^k = s at *
  linear_combination s * this + hs

theorem core (u v : ℤ) (q q0 q1 E0 E1 : ℝ) (hqR : q = u * q0 + v * q1) (hq0 : 1 ≤ q0)
    (hqq : q0 ≤ q1) (hq : 1 ≤ q) (hq3 : 3 * q ≤ 2 * q1) (hE0 : 0 < E0) (hE1 : 0 < E1)
    (hd : q1 * E0 + q0 * E1 = 1) (hdec : E1 ≤ E0) :
    q * (1 / (2 * q0 * q1)) ≤ |(u:ℝ) * E0 - v * E1| := by
  have hq1pos : 0 < q1 := by linarith
  have hq0pos : 0 < q0 := by linarith
  have hy : q0 * E1 ≤ q1 * E0 := by nlinarith
  have hyp : 0 < q0 * E1 := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (u:ℝ) * q0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (v:ℝ) * q1 := ⟨_, rfl⟩
  have hAB : A + B = q := by rw [hqR, hA, hB]
  have hT : q0 * q1 * ((u:ℝ) * E0 - v * E1) = A * (q1 * E0) - B * (q0 * E1) := by
    rw [hA, hB]; ring
  have hT2 : A * (q1 * E0) - B * (q0 * E1) = A - q * (q0 * E1) := by
    have : q1 * E0 = 1 - q0 * E1 := by linarith
    rw [this, ← hAB]; ring
  have key : q / 2 ≤ |A * (q1 * E0) - B * (q0 * E1)| := by
    rcases le_or_gt (u:ℝ) 0 with hu0 | hu0
    · have hA0 : A ≤ 0 := by rw [hA]; nlinarith
      have hv1 : 1 ≤ v := by
        by_contra hcon
        have : (v:ℝ) ≤ 0 := by exact_mod_cast (by omega : v ≤ 0)
        nlinarith
      have hv1' : (1:ℝ) ≤ v := by exact_mod_cast hv1
      have hB1 : q1 ≤ B := by rw [hB]; nlinarith
      rw [hT2]
      have h1 : A - q * (q0 * E1) ≤ -(q / 2) := by nlinarith
      have h2 := neg_abs_le (A - q * (q0 * E1))
      linarith [abs_nonneg (A - q * (q0 * E1))]
    · have hu1 : 1 ≤ u := by
        by_contra hcon
        have : (u:ℝ) ≤ 0 := by exact_mod_cast (by omega : u ≤ 0)
        linarith
      have hu1' : (1:ℝ) ≤ u := by exact_mod_cast hu1
      have hA1 : q0 ≤ A := by rw [hA]; nlinarith
      have hB0 : B ≤ 0 := by
        by_contra hcon
        push Not at hcon
        have hvv : 1 ≤ v := by
          by_contra hc2
          have : (v:ℝ) ≤ 0 := by exact_mod_cast (by omega : v ≤ 0)
          rw [hB] at hcon; nlinarith
        have hv1' : (1:ℝ) ≤ v := by exact_mod_cast hvv
        have : q1 ≤ B := by rw [hB]; nlinarith
        nlinarith
      have hAq : q ≤ A := by linarith
      have hx1 : (1:ℝ)/2 ≤ q1 * E0 := by linarith
      have hge : q / 2 ≤ A * (q1 * E0) - B * (q0 * E1) := by nlinarith
      exact hge.trans (le_abs_self _)
  have hfin : q / 2 ≤ q0 * q1 * |(u:ℝ) * E0 - v * E1| := by
    rw [← abs_of_pos (by positivity : 0 < q0 * q1), ← abs_mul, hT]; exact key
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

end Dev.L53

open Dev.L53 in
theorem chk_lemma_5_3 (a : ℕ → ℤ) (α : ℝ) (h : IsCFValue a α) (k : ℕ) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hqk : 3 * (q : ℤ) ≤ 2 * cfDen a (k + 1)) :
    (q : ℝ) * (1 / (2 * (cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ))) ≤ |(q : ℝ) * α - (p : ℝ)| := by
  obtain ⟨hq0, hqq⟩ := den_mono a h.1 k
  have hE0 := E_pos a α h k
  have hE1 := E_pos a α h (k+1)
  have hd := E_det a α k
  have hdec := E_dec a α h k
  have hdet := det a k
  have hsZ : ((-1:ℤ)^k) * ((-1:ℤ)^k) = 1 := by rw [← mul_pow]; simp
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (-1:ℤ)^k * ((q:ℤ) * cfNum a (k+1) - p * cfDen a (k+1)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = (-1:ℤ)^k * (p * cfDen a k - (q:ℤ) * cfNum a k) := ⟨_, rfl⟩
  have hqe : (q:ℤ) = u * cfDen a k + v * cfDen a (k+1) := by
    rw [hu, hv]; linear_combination (-((q:ℤ))) * hsZ + (-((-1:ℤ)^k*(q:ℤ))) * hdet
  have hpe : p = u * cfNum a k + v * cfNum a (k+1) := by
    rw [hu, hv]; linear_combination (-(p)) * hsZ + (-((-1:ℤ)^k*p)) * hdet
  have e1 : (q:ℝ) = (u:ℝ) * cfDen a k + v * cfDen a (k+1) := by exact_mod_cast hqe
  have e2 : (p:ℝ) = (u:ℝ) * cfNum a k + v * cfNum a (k+1) := by exact_mod_cast hpe
  have hDq : (-1:ℝ)^k * ((q:ℝ) * α - p) =
      (u:ℝ) * ((-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k)) -
      (v:ℝ) * ((-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1))) := by
    rw [e1, e2, pow_succ]
    ring
  have hE : |(q : ℝ) * α - (p : ℝ)| =
      |(u:ℝ) * ((-1 : ℝ) ^ k * ((cfDen a k : ℝ) * α - cfNum a k)) -
      (v:ℝ) * ((-1 : ℝ) ^ (k+1) * ((cfDen a (k+1) : ℝ) * α - cfNum a (k+1)))| := by
    rw [← hDq, abs_mul]; simp
  rw [hE]
  have hq0' : (1:ℝ) ≤ (cfDen a k : ℝ) := by exact_mod_cast hq0
  have hqq' : (cfDen a k : ℝ) ≤ cfDen a (k+1) := by exact_mod_cast hqq
  have hq3 : 3 * (q:ℝ) ≤ 2 * (cfDen a (k+1) : ℝ) := by exact_mod_cast hqk
  have hqpos : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact core u v q _ _ _ _ e1 hq0' hqq' hqpos hq3 hE0 hE1 hd hdec

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_5_3 := @SetMultCost.chk_lemma_5_3
