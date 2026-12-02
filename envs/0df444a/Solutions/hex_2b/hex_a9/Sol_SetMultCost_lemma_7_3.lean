-- Prove2me | solution 1 for SetMultCost.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:25:17.993612+00:00
-- url     : https://prove2.me/submissions/7b138be3-197b-4871-8c8a-060eedcb15ee

import Mathlib
import Definitions.hex_09.hex_66.Def_SetMultCost_cfDen
import Definitions.hex_f7.hex_2a.Def_SetMultCost_fibF
import Definitions.hex_cb.hex_82.Def_SetMultCost_alphaTildeDigits
import Definitions.hex_9d.hex_aa.Def_SetMultCost_thresholdSeq
import Definitions.hex_82.hex_29.Def_SetMultCost_IsSetMultilinearOn
import Definitions.hex_16.hex_7a.Def_SetMultCost_Circuit
import Definitions.hex_d0.hex_f5.Def_SetMultCost_Circuit_IsRestricted
import Definitions.hex_b7.hex_15.Def_SetMultCost_Circuit_IsHomogeneous
import Definitions.hex_92.hex_55.Def_SetMultCost_Circuit_IsSetMultilinear
import Definitions.hex_03.hex_67.Def_SetMultCost_relrk
import Definitions.hex_e2.hex_e8.Def_SetMultCost_IsMGood
import Definitions.hex_df.hex_51.Def_SetMultCost_IsTauSProduct
import Theorems.hex_56.hex_fc.Thm_SetMultCost_lemma_4_2
import Theorems.hex_ad.hex_1a.Thm_SetMultCost_lemma_4_4
import Theorems.hex_41.hex_3f.Thm_SetMultCost_lemma_5_5
universe u

section
namespace SetMultCost
namespace Dev.L73

theorem fib_add (k : ℕ) : fibF (k + 2) = fibF k + fibF (k + 1) := by
  unfold fibF; rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two]

theorem fib_pos (k : ℕ) : 1 ≤ fibF k := by
  unfold fibF; exact Nat.fib_pos.mpr (by omega)

section digits
variable (M c : ℕ)

theorem q0 : cfDen (alphaTildeDigits M c) 0 = 1 := rfl
theorem q1 : cfDen (alphaTildeDigits M c) 1 = 1 := rfl
theorem q2 : cfDen (alphaTildeDigits M c) 2 = 2 * c + 1 := by
  show alphaTildeDigits M c 2 * cfDen (alphaTildeDigits M c) 1 + cfDen (alphaTildeDigits M c) 0 = _
  simp [alphaTildeDigits, q0, q1]
theorem qs (i : ℕ) : cfDen (alphaTildeDigits M c) (i + 3) =
    (M : ℤ) ^ fibF i * cfDen (alphaTildeDigits M c) (i + 2) + cfDen (alphaTildeDigits M c) (i + 1) := rfl

variable {M c}

theorem q_ge (hM : 2 ≤ M) (hc : 1 ≤ c) : ∀ k, 1 ≤ cfDen (alphaTildeDigits M c) k ∧
    cfDen (alphaTildeDigits M c) k ≤ cfDen (alphaTildeDigits M c) (k + 1) := by
  intro k
  induction k with
  | zero => rw [q0, q1]; simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by omega, ?_⟩
    cases k with
    | zero => rw [q1, q2]; omega
    | succ k =>
      show _ ≤ cfDen (alphaTildeDigits M c) (k + 3)
      rw [qs]
      have : (1 : ℤ) ≤ (M : ℤ) ^ fibF k := one_le_pow₀ (by omega)
      nlinarith [q0 M c]

theorem q_mono (hM : 2 ≤ M) (hc : 1 ≤ c) : Monotone (cfDen (alphaTildeDigits M c)) :=
  monotone_nat_of_le_succ fun k => (q_ge hM hc k).2

theorem q_pos (hM : 2 ≤ M) (hc : 1 ≤ c) (k : ℕ) : 1 ≤ cfDen (alphaTildeDigits M c) k := (q_ge hM hc k).1

/-- D2: M q_{k+1} ≤ q_{k+2} for k ≥ 0 shifted: q (i+3) ≥ M * q (i+2). -/
theorem q_step (hM : 2 ≤ M) (hc : 1 ≤ c) (i : ℕ) :
    (M : ℤ) * cfDen (alphaTildeDigits M c) (i + 2) ≤ cfDen (alphaTildeDigits M c) (i + 3) := by
  rw [qs]
  have h1 : (M : ℤ) ≤ (M : ℤ) ^ fibF i := by
    calc (M : ℤ) = (M : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by omega) (fib_pos i)
  have := q_pos hM hc (i + 1)
  have := q_pos hM hc (i + 2)
  nlinarith

/-- c * q_j ≤ q_{j+2}. -/
theorem q_c (hM : 2 ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M) (j : ℕ) :
    (c : ℤ) * cfDen (alphaTildeDigits M c) j ≤ cfDen (alphaTildeDigits M c) (j + 2) := by
  cases j with
  | zero => rw [q0, q2]; omega
  | succ i =>
    have h1 := q_step hM hc i
    have h2 := q_mono hM hc (show i + 1 ≤ i + 2 by omega)
    have h3 := q_pos hM hc (i + 1)
    have : (c : ℤ) ≤ M := by exact_mod_cast hcM
    nlinarith

/-- D3 -/
theorem q_up (hM : 2 ≤ M) (hc : 1 ≤ c) : ∀ i : ℕ,
    ((M : ℤ) - 1) * cfDen (alphaTildeDigits M c) (i + 1) ≤ (2 * (c : ℤ) + 1) * ((M : ℤ) ^ fibF i - 1) ∧
    ((M : ℤ) - 1) * cfDen (alphaTildeDigits M c) (i + 2) ≤ (2 * (c : ℤ) + 1) * ((M : ℤ) ^ fibF (i + 1) - 1) := by
  intro i
  induction i with
  | zero =>
    have : fibF 0 = 1 := rfl
    have h1 : fibF 1 = 1 := rfl
    rw [this, h1, q1, q2]; simp
    constructor <;> nlinarith
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    rw [show i + 1 + 2 = i + 3 by ring, qs, fib_add]
    have hp : (0 : ℤ) ≤ (M : ℤ) ^ fibF i := by positivity
    have e : (M : ℤ) ^ (fibF i + fibF (i + 1)) = (M : ℤ) ^ fibF i * (M : ℤ) ^ fibF (i + 1) := pow_add _ _ _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp]


theorem p1 : cfNum (alphaTildeDigits M c) 1 = 1 := by
  simp [cfNum, alphaTildeDigits]
theorem p0 : cfNum (alphaTildeDigits M c) 0 = 0 := rfl
theorem p2 : cfNum (alphaTildeDigits M c) 2 = 2 * c := by
  show alphaTildeDigits M c 2 * cfNum (alphaTildeDigits M c) 1 + cfNum (alphaTildeDigits M c) 0 = _
  simp [alphaTildeDigits, p0, p1]
theorem ps (i : ℕ) : cfNum (alphaTildeDigits M c) (i + 3) =
    (M : ℤ) ^ fibF i * cfNum (alphaTildeDigits M c) (i + 2) + cfNum (alphaTildeDigits M c) (i + 1) := rfl

theorem w_nonneg (hc : 1 ≤ c) : ∀ k : ℕ,
    0 ≤ 2 * cfNum (alphaTildeDigits M c) (k + 1) - cfDen (alphaTildeDigits M c) (k + 1) ∧
    0 ≤ 2 * cfNum (alphaTildeDigits M c) (k + 2) - cfDen (alphaTildeDigits M c) (k + 2) := by
  intro k
  induction k with
  | zero =>
    rw [p1, q1, p2, q2]
    have : (1 : ℤ) ≤ c := by exact_mod_cast hc
    constructor <;> omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    rw [show k + 1 + 2 = k + 3 by ring, ps, qs]
    have hp : (0 : ℤ) ≤ (M : ℤ) ^ fibF k := by positivity
    nlinarith [mul_nonneg hp h2]

theorem u_inv (hM : 2 ≤ M) (hc : 1 ≤ c) : ∀ i : ℕ,
    0 ≤ cfDen (alphaTildeDigits M c) (i + 1) - cfNum (alphaTildeDigits M c) (i + 1) ∧
    (M : ℤ) ^ fibF (i + 1) ≤ M * (cfDen (alphaTildeDigits M c) (i + 2) - cfNum (alphaTildeDigits M c) (i + 2)) := by
  intro i
  induction i with
  | zero =>
    have h1 : fibF 1 = 1 := rfl
    rw [h1, p1, q1, p2, q2]; simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hMpos : (0 : ℤ) < M := by omega
    have hpos : 0 < cfDen (alphaTildeDigits M c) (i + 2) - cfNum (alphaTildeDigits M c) (i + 2) := by
      have : (0 : ℤ) < (M : ℤ) ^ fibF (i + 1) := by positivity
      by_contra hh
      push_neg at hh
      nlinarith
    refine ⟨hpos.le, ?_⟩
    rw [show i + 1 + 2 = i + 3 by ring, qs, ps, fib_add, show i + 1 + 1 = i + 2 by ring]
    have hp : (0 : ℤ) ≤ (M : ℤ) ^ fibF i := by positivity
    have e : (M : ℤ) ^ (fibF i + fibF (i + 1)) = (M : ℤ) ^ fibF i * (M : ℤ) ^ fibF (i + 1) := pow_add _ _ _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp]

theorem q_u (hM : 2 ≤ M) (hc : 1 ≤ c) (i : ℕ) :
    cfDen (alphaTildeDigits M c) (i + 2) ≤
      2 * (2 * (c : ℤ) + 1) * (cfDen (alphaTildeDigits M c) (i + 2) - cfNum (alphaTildeDigits M c) (i + 2)) := by
  have h1 := (q_up hM hc i).2
  have h2 := (u_inv hM hc i).2
  have hM1 : (0 : ℤ) < (M : ℤ) - 1 := by omega
  have hc0 : (0 : ℤ) < 2 * (c : ℤ) + 1 := by positivity
  have hM2 : (M : ℤ) ≤ 2 * ((M : ℤ) - 1) := by omega
  set u := cfDen (alphaTildeDigits M c) (i + 2) - cfNum (alphaTildeDigits M c) (i + 2) with hu
  have hu0 : 0 ≤ u := by
    have : (0 : ℤ) < (M : ℤ) ^ fibF (i + 1) := by positivity
    by_contra hh; push_neg at hh; nlinarith
  have h3 : ((M : ℤ) - 1) * cfDen (alphaTildeDigits M c) (i + 2) ≤ ((M : ℤ) - 1) * (2 * (2 * (c : ℤ) + 1) * u) := by
    nlinarith [mul_nonneg hu0 hc0.le]
  exact le_of_mul_le_mul_left h3 hM1

theorem alpha_bounds (hM : 2 ≤ M) (hc : 1 ≤ c) {α : ℝ} (h : IsCFValue (alphaTildeDigits M c) α) :
    1 / 2 ≤ α ∧ α < 1 := by
  have hT := h.2
  have hq : ∀ k, (0 : ℝ) < (cfDen (alphaTildeDigits M c) k : ℝ) := fun k => by
    have := q_pos hM hc k
    exact_mod_cast (by omega : (0 : ℤ) < _)
  constructor
  · refine ge_of_tendsto hT ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have := (w_nonneg (M := M) hc i).1
    have h' : (cfDen (alphaTildeDigits M c) (i + 1) : ℝ) ≤ 2 * (cfNum (alphaTildeDigits M c) (i + 1) : ℝ) := by
      exact_mod_cast (by omega : cfDen (alphaTildeDigits M c) (i + 1) ≤ 2 * cfNum (alphaTildeDigits M c) (i + 1))
    rw [le_div_iff₀ (hq _)]
    linarith
  · have hδ : (0 : ℝ) < 1 / (2 * (2 * (c : ℝ) + 1)) := by positivity
    have hle : α ≤ 1 - 1 / (2 * (2 * (c : ℝ) + 1)) := by
      refine le_of_tendsto hT ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      have h' := q_u hM hc i
      have h'' : (cfDen (alphaTildeDigits M c) (i + 2) : ℝ) ≤
          2 * (2 * (c : ℝ) + 1) * ((cfDen (alphaTildeDigits M c) (i + 2) : ℝ) - (cfNum (alphaTildeDigits M c) (i + 2) : ℝ)) := by
        exact_mod_cast h'
      rw [div_le_iff₀ (hq _)]
      have hc' : (0 : ℝ) < 2 * (2 * (c : ℝ) + 1) := by positivity
      have : 1 / (2 * (2 * (c : ℝ) + 1)) * (cfDen (alphaTildeDigits M c) (i + 2) : ℝ) ≤
          (cfDen (alphaTildeDigits M c) (i + 2) : ℝ) - (cfNum (alphaTildeDigits M c) (i + 2) : ℝ) := by
        rw [one_div, inv_mul_le_iff₀ hc']; linarith
      linarith
    linarith

end digits

section tau
variable {M c m : ℕ}

def Nn (M c k : ℕ) : ℕ := (cfDen (alphaTildeDigits M c) k).toNat

def Vv (M c m j : ℕ) : ℕ := if j = 0 then 1 else 6 * m * (Nn M c (j + 1) * Nn M c j)

noncomputable def tau (M c m : ℕ) : ℕ → ℕ :=
  thresholdSeq (altRestriction c) (alphaTildeDigits M c) (m : ℝ) 1

theorem Nn_cast (hM : 2 ≤ M) (hc : 1 ≤ c) (k : ℕ) :
    ((Nn M c k : ℕ) : ℤ) = cfDen (alphaTildeDigits M c) k := by
  unfold Nn
  exact Int.toNat_of_nonneg (by have := q_pos hM hc k; omega)

theorem Nn_ge (hM : 2 ≤ M) (hc : 1 ≤ c) (k : ℕ) : 1 ≤ Nn M c k := by
  have := Nn_cast hM hc k
  have := q_pos hM hc k
  omega

theorem Nn_c (hM : 2 ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M) (j : ℕ) : c * Nn M c j ≤ Nn M c (j + 2) := by
  have := Nn_cast hM hc j
  have := Nn_cast hM hc (j + 2)
  have := q_c hM hc hcM j
  have h : ((c * Nn M c j : ℕ) : ℤ) ≤ ((Nn M c (j + 2) : ℕ) : ℤ) := by
    push_cast; rw [Nn_cast hM hc j, Nn_cast hM hc (j + 2)]; exact this
  exact_mod_cast h

theorem Nn_step (hM : 2 ≤ M) (hc : 1 ≤ c) (i : ℕ) :
    Nn M c (i + 3) = M ^ fibF i * Nn M c (i + 2) + Nn M c (i + 1) := by
  have h1 := Nn_cast hM hc i
  have h2 := Nn_cast hM hc (i + 1)
  have h3 := Nn_cast hM hc (i + 2)
  have h4 := Nn_cast hM hc (i + 3)
  have := qs M c i
  have h : ((Nn M c (i + 3) : ℕ) : ℤ) = ((M ^ fibF i * Nn M c (i + 2) + Nn M c (i + 1) : ℕ) : ℤ) := by
    push_cast; rw [h4, h3, h2]; exact this
  exact_mod_cast h

theorem Nn1 : Nn M c 1 = 1 := by simp [Nn, q1]
theorem Nn2 : Nn M c 2 = 2 * c + 1 := by
  unfold Nn; rw [q2]; omega

theorem F2 (hM : 2 ≤ M) (hc : 1 ≤ c) (hm : 100 * c ^ 2 * m ≤ M) (hm1 : 1 ≤ m) (j : ℕ) :
    9 * m * c * Nn M c (j + 1) < M ^ fibF j := by
  have hq := (q_up hM hc j).1
  have hN := Nn_cast hM hc (j + 1)
  have hX : (1 : ℤ) ≤ (M : ℤ) ^ fibF j := one_le_pow₀ (by omega)
  have hmM : (100 : ℤ) * c ^ 2 * m ≤ M := by exact_mod_cast hm
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hm1' : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hb : 9 * (m : ℤ) * c * (2 * c + 1) ≤ (M : ℤ) - 1 := by
    have : (c : ℤ) ≤ c ^ 2 := by nlinarith
    have h1 : (m : ℤ) * c ≤ m * c ^ 2 := by nlinarith
    nlinarith
  have hM1 : (0 : ℤ) < (M : ℤ) - 1 := by omega
  have h3 : ((M : ℤ) - 1) * (9 * m * c * (Nn M c (j + 1) : ℤ)) < ((M : ℤ) - 1) * (M : ℤ) ^ fibF j := by
    have h5 : ((M : ℤ) - 1) * (9 * m * c * (Nn M c (j + 1) : ℤ)) ≤ 9 * m * c * ((2 * c + 1) * ((M : ℤ) ^ fibF j - 1)) := by
      rw [hN]; nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℤ) ≤ 9 * m) (by positivity : (0:ℤ) ≤ c)) (sub_nonneg.2 hq)]
    have h6 : 9 * (m : ℤ) * c * ((2 * c + 1) * ((M : ℤ) ^ fibF j - 1)) ≤ ((M : ℤ) - 1) * ((M : ℤ) ^ fibF j - 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hX)]
    nlinarith
  have := lt_of_mul_lt_mul_left h3 hM1.le
  have h7 : ((9 * m * c * Nn M c (j + 1) : ℕ) : ℤ) < ((M ^ fibF j : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast h7


theorem tidx (hM : 2 ≤ M) (hc : 1 ≤ c) (t k : ℕ) (h1 : 3 * t < 2 * Nn M c (k + 1))
    (h2 : 2 * Nn M c k ≤ 3 * t) : thresholdIndex (alphaTildeDigits M c) t = k + 1 := by
  unfold thresholdIndex
  have hk1 : (k + 1) ∈ {j : ℕ | 3 * (t : ℤ) < 2 * cfDen (alphaTildeDigits M c) j} := by
    show 3 * (t : ℤ) < 2 * cfDen (alphaTildeDigits M c) (k + 1)
    rw [← Nn_cast hM hc]; exact_mod_cast h1
  apply le_antisymm (Nat.sInf_le hk1)
  have hmem := Nat.sInf_mem ⟨k + 1, hk1⟩
  by_contra hlt
  push_neg at hlt
  have h3 : 3 * (t : ℤ) < 2 * cfDen (alphaTildeDigits M c) (sInf {j : ℕ | 3 * (t : ℤ) < 2 * cfDen (alphaTildeDigits M c) j}) := hmem
  have h4 := q_mono hM hc (show sInf {j : ℕ | 3 * (t : ℤ) < 2 * cfDen (alphaTildeDigits M c) j} ≤ k by omega)
  have h5 : 2 * (Nn M c k : ℤ) ≤ 3 * t := by exact_mod_cast h2
  rw [Nn_cast hM hc] at h5
  omega

theorem tau_succ (hM : 2 ≤ M) (hc : 1 ≤ c) (i k : ℕ)
    (hk : thresholdIndex (alphaTildeDigits M c) (tau M c m i) = k + 1) :
    tau M c m (i + 1) = (min (altRestriction c (i + 1) * ((tau M c m i : ℕ) : ℕ∞))
      ((6 * m * (Nn M c (k + 1) * Nn M c k) : ℕ) : ℕ∞)).toNat := by
  have e1 : ((cfDen (alphaTildeDigits M c) (k + 1) * cfDen (alphaTildeDigits M c) k : ℤ) : ℝ) =
      ((Nn M c (k + 1) * Nn M c k : ℕ) : ℝ) := by
    rw [← Nn_cast hM hc, ← Nn_cast hM hc]; push_cast; ring
  have e2 : ⌊6 * (m : ℝ) * ((1 : ℕ) : ℝ) * ((cfDen (alphaTildeDigits M c) (k + 1) * cfDen (alphaTildeDigits M c) k : ℤ) : ℝ)⌋₊ =
      6 * m * (Nn M c (k + 1) * Nn M c k) := by
    rw [e1]
    have : 6 * (m : ℝ) * ((1 : ℕ) : ℝ) * ((Nn M c (k + 1) * Nn M c k : ℕ) : ℝ) =
        ((6 * m * (Nn M c (k + 1) * Nn M c k) : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  unfold tau at hk ⊢
  rw [thresholdSeq]
  simp only [hk, Nat.add_sub_cancel, e2]

theorem enat_min (a b : ℕ) : min ((a : ℕ) : ℕ∞) (b : ℕ∞) = ((min a b : ℕ) : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

theorem tau_odd (hM : 2 ≤ M) (hc : 1 ≤ c) (j k : ℕ)
    (hk : thresholdIndex (alphaTildeDigits M c) (tau M c m (2 * j)) = k + 1) :
    tau M c m (2 * j + 1) = min (c * tau M c m (2 * j)) (6 * m * (Nn M c (k + 1) * Nn M c k)) := by
  rw [tau_succ hM hc _ k hk]
  have : altRestriction c (2 * j + 1) = (c : ℕ∞) := by
    simp [altRestriction]
  rw [this]
  rw [← Nat.cast_mul, enat_min]
  simp

theorem tau_even (hM : 2 ≤ M) (hc : 1 ≤ c) (j k : ℕ) (ht : tau M c m (2 * j + 1) ≠ 0)
    (hk : thresholdIndex (alphaTildeDigits M c) (tau M c m (2 * j + 1)) = k + 1) :
    tau M c m (2 * j + 2) = 6 * m * (Nn M c (k + 1) * Nn M c k) := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, tau_succ hM hc _ k hk]
  have : altRestriction c (2 * j + 1 + 1) = ⊤ := by
    simp [altRestriction, Nat.odd_add_one, Nat.odd_iff]
  rw [this, ENat.top_mul (by exact_mod_cast ht)]
  simp


theorem Vv_pos (hM : 2 ≤ M) (hc : 1 ≤ c) (hm1 : 1 ≤ m) (j : ℕ) : 1 ≤ Vv M c m j := by
  unfold Vv
  split_ifs
  · exact le_rfl
  · have := Nn_ge hM hc (j + 1)
    have := Nn_ge hM hc j
    have : 1 ≤ Nn M c (j + 1) * Nn M c j := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith

theorem idx_gen (hM : 2 ≤ M) (hc : 1 ≤ c) (hm : 100 * c ^ 2 * m ≤ M) (hm1 : 1 ≤ m) (j t : ℕ)
    (h1 : 6 * m * (Nn M c (j + 2) * Nn M c (j + 1)) ≤ t)
    (h2 : t ≤ c * (6 * m * (Nn M c (j + 2) * Nn M c (j + 1)))) :
    thresholdIndex (alphaTildeDigits M c) t = j + 3 := by
  have hF := F2 hM hc hm hm1 j
  have hs := Nn_step hM hc j
  have hX := Nn_ge hM hc (j + 2)
  have hY := Nn_ge hM hc (j + 1)
  apply tidx hM hc t (j + 2)
  · rw [show j + 2 + 1 = j + 3 by ring, hs]
    have h3 : Nn M c (j + 2) * (9 * m * c * Nn M c (j + 1) + 1) ≤ Nn M c (j + 2) * M ^ fibF j :=
      Nat.mul_le_mul_left _ hF
    nlinarith
  · have hmY : 1 ≤ m * Nn M c (j + 1) := Nat.mul_pos hm1 hY
    nlinarith [Nat.mul_le_mul_left (Nn M c (j + 2)) hmY]

theorem Vle (hM : 2 ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M) (hm1 : 1 ≤ m) (j : ℕ) :
    c * Vv M c m j ≤ 6 * m * (Nn M c (j + 2) * Nn M c (j + 1)) := by
  cases j with
  | zero =>
    simp only [Vv, if_true]
    show c * 1 ≤ 6 * m * (Nn M c 2 * Nn M c 1)
    rw [Nn1, Nn2]
    nlinarith
  | succ i =>
    have h := Nn_c hM hc hcM (i + 1)
    simp only [Vv, Nat.succ_ne_zero, if_false]
    have : c * (Nn M c (i + 1 + 1) * Nn M c (i + 1)) ≤ Nn M c (i + 1 + 2) * Nn M c (i + 1 + 1) := by
      nlinarith [Nat.zero_le (Nn M c (i + 1 + 1)), Nn_ge hM hc (i + 1 + 1)]
    nlinarith

theorem inv (hM : 2 ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M) (hm : 100 * c ^ 2 * m ≤ M) (hm1 : 1 ≤ m) :
    ∀ j : ℕ, tau M c m (2 * j) = Vv M c m j ∧
      thresholdIndex (alphaTildeDigits M c) (Vv M c m j) = j + 2 ∧
      thresholdIndex (alphaTildeDigits M c) (c * Vv M c m j) = j + 2 := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Vv, if_true]
      apply tidx hM hc 1 1 <;> simp [Nn1, Nn2] <;> omega
    · simp only [Vv, if_true, mul_one]
      apply tidx hM hc c 1 <;> simp [Nn1, Nn2] <;> omega
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have ho : tau M c m (2 * j + 1) = c * Vv M c m j := by
      rw [tau_odd hM hc j (j + 1) (by rw [h1]; exact h2), h1]
      exact min_eq_left (Vle (m := m) hM hc hcM hm1 j)
    have he : tau M c m (2 * j + 2) = Vv M c m (j + 1) := by
      rw [tau_even hM hc j (j + 1) (by rw [ho]; have := Vv_pos hM hc hm1 j; positivity)
        (by rw [ho]; exact h3)]
      simp [Vv]
    refine ⟨by rw [show 2 * (j + 1) = 2 * j + 2 by ring]; exact he, ?_, ?_⟩
    · have : Vv M c m (j + 1) = 6 * m * (Nn M c (j + 1 + 1) * Nn M c (j + 1)) := by simp [Vv]
      rw [show j + 1 + 2 = j + 3 by ring]
      apply idx_gen hM hc hm hm1 j
      · exact this.symm.le
      · rw [this]; nlinarith [Nat.zero_le (6 * m * (Nn M c (j + 2) * Nn M c (j + 1)))]
    · have : Vv M c m (j + 1) = 6 * m * (Nn M c (j + 1 + 1) * Nn M c (j + 1)) := by simp [Vv]
      rw [show j + 1 + 2 = j + 3 by ring]
      apply idx_gen hM hc hm hm1 j
      · rw [this]; nlinarith [Nat.zero_le (6 * m * (Nn M c (j + 2) * Nn M c (j + 1)))]
      · rw [this]

theorem tau_mono (hM : 2 ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M) (hm : 100 * c ^ 2 * m ≤ M) (hm1 : 1 ≤ m) :
    ∀ i, tau M c m i ≤ tau M c m (i + 1) := by
  intro i
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨h1, h2, h3⟩ := inv hM hc hcM hm hm1 j
    have ho : tau M c m (2 * j + 1) = c * Vv M c m j := by
      rw [tau_odd hM hc j (j + 1) (by rw [h1]; exact h2), h1]
      exact min_eq_left (Vle (m := m) hM hc hcM hm1 j)
    rw [ho, h1]
    nlinarith [Vv_pos hM hc hm1 j]
  · obtain ⟨h1, h2, h3⟩ := inv hM hc hcM hm hm1 j
    have ho : tau M c m (2 * j + 1) = c * Vv M c m j := by
      rw [tau_odd hM hc j (j + 1) (by rw [h1]; exact h2), h1]
      exact min_eq_left (Vle (m := m) hM hc hcM hm1 j)
    have he : tau M c m (2 * j + 2) = Vv M c m (j + 1) := by
      rw [tau_even hM hc j (j + 1) (by rw [ho]; have := Vv_pos hM hc hm1 j; positivity)
        (by rw [ho]; exact h3)]
      simp [Vv]
    rw [ho, show 2 * j + 1 + 1 = 2 * j + 2 by ring, he]
    have := Vle (m := m) hM hc hcM hm1 j
    have e : Vv M c m (j + 1) = 6 * m * (Nn M c (j + 1 + 1) * Nn M c (j + 1)) := by simp [Vv]
    rw [e]; exact this


set_option maxHeartbeats 1000000 in
theorem Vbound (hM : 2 ≤ M) (hc : 1 ≤ c) (hm : 100 * c ^ 2 * m ≤ M) (hM2 : 200 * c ^ 2 ≤ M)
    (hm1 : 1 ≤ m) (e : ℕ) :
    3 * Vv M c m (e + 1) < 2 * M ^ (fibF (e + 2) - 1) := by
  have hA := (q_up hM hc e).1
  have hB := (q_up hM hc e).2
  have hNA := Nn_cast hM hc (e + 1)
  have hNB := Nn_cast hM hc (e + 2)
  have hApos := Nn_ge hM hc (e + 1)
  have hBpos := Nn_ge hM hc (e + 2)
  have hA1 : (1 : ℤ) ≤ ((Nn M c (e + 1) : ℕ) : ℤ) := by exact_mod_cast hApos
  have hB1 : (1 : ℤ) ≤ ((Nn M c (e + 2) : ℕ) : ℤ) := by exact_mod_cast hBpos
  have hVv : (Vv M c m (e + 1) : ℤ) = 6 * m * (((Nn M c (e + 1) : ℕ) : ℤ) * ((Nn M c (e + 2) : ℕ) : ℤ)) := by
    simp only [Vv, Nat.succ_ne_zero, if_false]
    push_cast
    ring
  rw [hNA] at hA1 hVv
  rw [hNB] at hB1 hVv
  generalize cfDen (alphaTildeDigits M c) (e + 1) = A at hA hA1 hVv
  generalize cfDen (alphaTildeDigits M c) (e + 2) = B at hB hB1 hVv
  set X : ℤ := (M : ℤ) ^ fibF e with hX
  set Y : ℤ := (M : ℤ) ^ fibF (e + 1) with hY
  set Z : ℤ := (M : ℤ) ^ (fibF (e + 2) - 1) with hZ
  have hXY : X * Y = M * Z := by
    have hf : fibF (e + 2) = fibF e + fibF (e + 1) := fib_add e
    have h2 : 1 ≤ fibF (e + 2) := fib_pos _
    rw [hX, hY, hZ, ← pow_add, ← hf, ← pow_succ']
    congr 1; omega
  have hX0 : (0 : ℤ) ≤ X := by positivity
  have hY0 : (0 : ℤ) ≤ Y := by positivity
  have hZ0 : (0 : ℤ) < Z := by positivity
  have hMM : (0 : ℤ) < (M : ℤ) - 1 := by omega
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hm1' : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hmM : (100 : ℤ) * c ^ 2 * m ≤ M := by exact_mod_cast hm
  have hM200 : (200 : ℤ) ≤ M := by
    have : (200 : ℤ) * c ^ 2 ≤ M := by exact_mod_cast hM2
    nlinarith
  have hA' : ((M : ℤ) - 1) * A ≤ (2 * c + 1) * X := by nlinarith
  have hB' : ((M : ℤ) - 1) * B ≤ (2 * c + 1) * Y := by nlinarith
  have hAB : ((M : ℤ) - 1) ^ 2 * (A * B) ≤ (2 * c + 1) ^ 2 * (M * Z) := by
    rw [← hXY]
    have := mul_le_mul hA' hB' (by positivity) (by positivity)
    nlinarith
  -- 100 c^2 (M-1)^2 A B * 6 ≤ 6 M (2c+1)^2 M Z ≤ 54 c^2 M^2 Z
  have h1 : 100 * (c : ℤ) ^ 2 * (((M : ℤ) - 1) ^ 2 * (6 * m * (A * B))) ≤ 54 * c ^ 2 * (M ^ 2 * Z) := by
    have h2 : (100 * (c : ℤ) ^ 2 * m) * (((M : ℤ) - 1) ^ 2 * (A * B)) ≤ M * ((2 * c + 1) ^ 2 * (M * Z)) := by
      have hp : 0 ≤ ((M : ℤ) - 1) ^ 2 * (A * B) := by positivity
      have := mul_le_mul hmM hAB hp (by positivity)
      linarith
    have h3 : (2 * (c : ℤ) + 1) ^ 2 ≤ 9 * c ^ 2 := by nlinarith
    have h4 : (M : ℤ) * ((2 * c + 1) ^ 2 * (M * Z)) ≤ M * (9 * c ^ 2 * (M * Z)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have h5 : 100 * (((M : ℤ) - 1) ^ 2 * (6 * m * (A * B))) ≤ 54 * (M ^ 2 * Z) := by
    have hc2 : (0 : ℤ) < (c : ℤ) ^ 2 := by positivity
    have : (c : ℤ) ^ 2 * (100 * (((M : ℤ) - 1) ^ 2 * (6 * m * (A * B)))) ≤ (c : ℤ) ^ 2 * (54 * (M ^ 2 * Z)) := by
      linarith [h1]
    exact le_of_mul_le_mul_left this hc2
  have h6 : (39601 : ℤ) * M ^ 2 ≤ 40000 * ((M : ℤ) - 1) ^ 2 := by nlinarith
  have hV : (0 : ℤ) ≤ 6 * m * (A * B) := by positivity
  have h7 : (39601 : ℤ) * (6 * m * (A * B)) ≤ 21600 * Z := by
    have h8 : (M : ℤ) ^ 2 * (39601 * (6 * m * (A * B))) ≤ (M : ℤ) ^ 2 * (21600 * Z) := by
      linarith [mul_le_mul_of_nonneg_right h6 hV, h5]
    exact le_of_mul_le_mul_left h8 (by positivity)
  have : ((3 * Vv M c m (e + 1) : ℕ) : ℤ) < ((2 * M ^ (fibF (e + 2) - 1) : ℕ) : ℤ) := by
    push_cast
    rw [hVv]
    have : ((M : ℤ) ^ (fibF (e + 2) - 1)) = Z := hZ.symm
    rw [this]
    nlinarith
  exact_mod_cast this

end tau

theorem hom_of_sm {σ ι F : Type*} [CommSemiring F] [Fintype ι] [DecidableEq ι] (part : σ → ι)
    (T : Finset ι) (Q : MvPolynomial σ F) (h : IsSetMultilinearOn part T Q) :
    Q.IsHomogeneous T.card := by
  intro m hm
  have hm' := MvPolynomial.mem_support_iff.2 hm
  have h1 := h m hm'
  rw [Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  have : (m.sum fun x e => e) = ∑ i, m.sum fun x e => if part x = i then e else 0 := by
    unfold Finsupp.sum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [this]
  simp [h1]

end Dev.L73

open Dev.L73

theorem chk_lemma_7_3 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ,
      ∀ (F : Type u) [Field F] (Δ c M d n : ℕ) (α : ℝ), 1 ≤ Δ → 1 ≤ c → 2 ≤ d → n₀ ≤ n →
        (2 : ℝ) / 3 * (M : ℝ) ^ R Δ ≤ (d : ℝ) → d ≤ M ^ R Δ → 200 * c ^ 2 ≤ M →
        IsCFValue (alphaTildeDigits M c) α → (d : ℝ) ≤ (n : ℝ) ^ α →
        ∀ (P : Finset (Fin d)) (Φ : Circuit (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) F),
          Φ.IsRestricted (2 * Δ) (altRestriction c) → Φ.IsSetMultilinear Sigma.fst →
          IsSetMultilinearOn Sigma.fst Finset.univ Φ.value →
          relrk n α P Finset.univ Φ.value ≤
            (Φ.size : ℝ) * (n : ℝ) ^ (-(c₀ * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (c : ℝ) ^ 2)) := by
  refine ⟨1 / 800, by norm_num, 4, ?_⟩
  intro F _ Δ c M d n α hΔ hc hd hn0 hdM1 hdM2 hM hα hdn P Φ hres hsm hv
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hcM : c ≤ M := by omega
  have hM2 : 2 ≤ M := by nlinarith
  obtain ⟨m, hmdef⟩ : ∃ m, m = M / (100 * c ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < 100 * c ^ 2 := by positivity
  have hm2 : 2 ≤ m := by
    rw [hmdef, Nat.le_div_iff_mul_le hcpos]; omega
  have hm1 : 1 ≤ m := by omega
  have hmM : 100 * c ^ 2 * m ≤ M := by
    rw [hmdef]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hmlow : M < 200 * c ^ 2 * m := by
    have h1 : M < 100 * c ^ 2 * (m + 1) := by
      rw [hmdef]; rw [mul_comm]
      have := Nat.lt_succ_self (M / (100 * c ^ 2))
      exact (Nat.div_lt_iff_lt_mul hcpos).1 this |>.trans_le (by rw [mul_comm])
    nlinarith
  obtain ⟨hα12, hα1⟩ := alpha_bounds hM2 hc hα
  have hgood := lemma_5_5 (altRestriction c) (alphaTildeDigits M c) α hα hα12 hα1 (m : ℝ)
    (by positivity) 1 le_rfl (2 * Δ)
  change IsMGood α (m : ℝ) (tau M c m) (tauS (2 * Δ) (altRestriction c) (tau M c m)) at hgood
  obtain ⟨e, rfl⟩ : ∃ e, Δ = e + 1 := ⟨Δ - 1, by omega⟩
  -- τ_{2Δ} < d
  have hτ2 : tau M c m (2 * (e + 1)) = Vv M c m (e + 1) :=
    (inv hM2 hc hcM hmM hm1 (e + 1)).1
  have hRe : R (e + 1) = fibF (e + 2) - 1 := rfl
  have hτd : tau M c m (2 * (e + 1)) < d := by
    rw [hτ2]
    have h1 := Vbound hM2 hc hmM hM (by omega) e
    rw [← hRe] at h1
    have h2 : (3 * Vv M c m (e + 1) : ℝ) < 2 * (M : ℝ) ^ R (e + 1) := by exact_mod_cast h1
    have h3 : (Vv M c m (e + 1) : ℝ) < d := by linarith
    exact_mod_cast h3
  have hmono : MonotoneOn (tau M c m) (Set.Iic (2 * (e + 1))) :=
    (monotone_nat_of_le_succ (tau_mono hM2 hc hcM hmM hm1)).monotoneOn _
  have hhom : Φ.IsHomogeneous := fun v => by
    obtain ⟨T, hT⟩ := hsm v
    exact ⟨T.card, hom_of_sm Sigma.fst T _ hT⟩
  have hdeg : Φ.value.IsHomogeneous d := by
    have := hom_of_sm Sigma.fst Finset.univ _ hv
    simpa using this
  obtain ⟨Gs, hlen, hval, hG⟩ := lemma_4_2 (F := F) (ι := Fin d) (altRestriction c) (2 * (e + 1))
    d (tau M c m) Φ hres hhom hdeg hmono hτd rfl Sigma.fst Finset.univ
  have hα0 : 0 < α := hgood.1
  have hαle : α ≤ 1 := hgood.2.1
  have h44 := (lemma_4_4 F hd (2 * (e + 1)) (tau M c m) hmono hτd rfl
    (tauS (2 * (e + 1)) (altRestriction c) (tau M c m)) (Finset.filter_subset _ _) (m : ℝ)
    (by positivity) α hα0 hαle hdn hgood P).2 Gs.length (fun i => Gs.get i)
    (fun i => (hG _ (List.get_mem _ _)).2.2 hsm hv) (fun i => (hG _ (List.get_mem _ _)).1)
  have hsum : Φ.value = ∑ i : Fin Gs.length, (Gs.get i).prod := by
    rw [hval]
    have : Gs.map List.prod = List.ofFn (fun i : Fin Gs.length => (Gs.get i).prod) := by
      apply List.ext_getElem <;> simp
    rw [this, List.sum_ofFn]
  rw [hsum]
  refine h44.trans ?_
  -- final arithmetic
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hs : (Gs.length : ℝ) ≤ Φ.size := by exact_mod_cast hlen
  have hRpos : 0 < R (e + 1) := by
    rw [hRe, fib_add]
    have := fib_pos e
    have := fib_pos (e + 1)
    omega
  have hdR : (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) ≤ M := by
    have h1 : (d : ℝ) ≤ (M : ℝ) ^ R (e + 1) := by exact_mod_cast hdM2
    calc (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) ≤ ((M : ℝ) ^ R (e + 1)) ^ (1 / (R (e + 1) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = M := by
          rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hRpos.ne'
  have hmR : (M : ℝ) ≤ 200 * (c : ℝ) ^ 2 * m := by exact_mod_cast hmlow.le
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hc0 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hexp : 1 / 800 * (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) / (c : ℝ) ^ 2 ≤ (m : ℝ) / 4 := by
    rw [div_le_iff₀ hc0]
    have : (0 : ℝ) ≤ (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) := by positivity
    nlinarith
  have hx : (n : ℝ) ^ (-((m : ℝ) / 4)) ≤ (n : ℝ) ^ (-(1 / 800 * (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) / (c : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2x : 2 * (n : ℝ) ^ (-((m : ℝ) / 2)) ≤ (n : ℝ) ^ (-((m : ℝ) / 4)) := by
    have hsq : (2 : ℝ) ≤ (n : ℝ) ^ ((m : ℝ) / 4) := by
      calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow]
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hn4 (by norm_num)
        _ ≤ (n : ℝ) ^ ((m : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have e1 : (n : ℝ) ^ (-((m : ℝ) / 2)) = (n : ℝ) ^ (-((m : ℝ) / 4)) * (n : ℝ) ^ (-((m : ℝ) / 4)) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have e2 : (n : ℝ) ^ (-((m : ℝ) / 4)) * (n : ℝ) ^ ((m : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hnpos]; simp
    have hpos : 0 < (n : ℝ) ^ (-((m : ℝ) / 4)) := by positivity
    rw [e1]
    nlinarith
  have hpos2 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 800 * (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) / (c : ℝ) ^ 2)) := by positivity
  calc 2 * (Gs.length : ℝ) * (n : ℝ) ^ (-((m : ℝ) / 2))
      = (Gs.length : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) / 2))) := by ring
    _ ≤ (Gs.length : ℝ) * (n : ℝ) ^ (-((m : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_left h2x (by positivity)
    _ ≤ (Φ.size : ℝ) * (n : ℝ) ^ (-(1 / 800 * (d : ℝ) ^ (1 / (R (e + 1) : ℝ)) / (c : ℝ) ^ 2)) := by
        apply mul_le_mul hs hx (by positivity) (by positivity)

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_7_3 := @SetMultCost.chk_lemma_7_3
