-- Prove2me | solution 1 for KhintchineTwoRegime.sixProfile_K
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T16:25:51.865437+00:00
-- url     : https://prove2.me/submissions/44889306-46bc-4d37-a4c5-3daa0301d9aa

import Mathlib
import Definitions.hex_30.hex_f6.Def_KhintchineTwoRegime_K
import Definitions.hex_2b.hex_10.Def_KhintchineTwoRegime_sixProfile
import Definitions.hex_7a.hex_78.Def_KhintchineTwoRegime_Abound

open KhintchineTwoRegime

theorem sixK_consSum (m : ℕ) (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ ε, f ε = ∑ b : Bool, ∑ ε : Fin m → Bool, f (Fin.cons b ε) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sixK_peel (m k : ℕ) (c : ℕ → ℝ) (a : ℝ) :
    ∑ ε : Fin (m + 1) → Bool,
        |a + ∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * c (k + i.val)| =
      ∑ ε : Fin m → Bool,
        |(a + c k) + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + 1 + i.val)| +
      ∑ ε : Fin m → Bool,
        |(a - c k) + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + 1 + i.val)| := by
  rw [sixK_consSum, Fintype.sum_bool]
  have h : ∀ (b : Bool) (ε : Fin m → Bool),
      ∑ i : Fin (m + 1), (if (Fin.cons b ε : Fin (m + 1) → Bool) i then (1 : ℝ) else -1) *
          c (k + i.val)
        = (if b then (1 : ℝ) else -1) * c k +
          ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + 1 + i.val) := by
    intro b ε
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + (i.val + 1) = k + 1 + i.val by ring]
  simp only [h]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1; simp only [if_true, one_mul]; ring
  · refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1; simp only [Bool.false_eq_true, if_false, neg_mul, one_mul]; ring

theorem sixK_base (m k : ℕ) (c : ℕ → ℝ) (hc : ∀ i : ℕ, c (k + i) = 0) (a : ℝ) :
    ∑ ε : Fin m → Bool,
        |a + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (k + i.val)| = 2 ^ m * |a| := by
  simp [hc]

theorem solution (n : ℕ) (hn : 6 ≤ n) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (Real.sqrt (2 - Real.sqrt 2)) (Real.sqrt (2 - Real.sqrt 966 / 22))) :
    K n (sixProfile n τ) = Abound ((2 - τ ^ 2) / Real.sqrt 2) := by
  obtain ⟨h1, h2⟩ := hτ
  have hτ0 : 0 ≤ τ := le_trans (Real.sqrt_nonneg _) h1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hs2lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h966 : 31 < Real.sqrt 966 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h966' : Real.sqrt 966 < 32 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht1 : 2 - Real.sqrt 2 ≤ τ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have ht2 : τ ^ 2 ≤ 2 - Real.sqrt 966 / 22 := by
    have := pow_le_pow_left₀ hτ0 h2 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hd0 : 0 ≤ 2 - τ ^ 2 := by linarith
  have hd1 : 2 - τ ^ 2 ≤ Real.sqrt 2 := by linarith
  have hdsq : (2 - τ ^ 2) ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ hd0 hd1 2; linarith
  have hrad : 0 ≤ τ ^ 2 - τ ^ 4 / 4 - 1 / 2 := by nlinarith
  have hsq : Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) ^ 2 = τ ^ 2 - τ ^ 4 / 4 - 1 / 2 :=
    Real.sq_sqrt hrad
  have hr2 : ((2 - τ ^ 2) / (2 * Real.sqrt 2)) ^ 2 = (2 - τ ^ 2) ^ 2 / 8 := by
    rw [div_pow, mul_pow, hs2]; norm_num
  have hr0 : 0 ≤ (2 - τ ^ 2) / (2 * Real.sqrt 2) := by positivity
  have hrs : Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) ≤ (2 - τ ^ 2) / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hr0, ?_⟩
    rw [hr2]; nlinarith
  -- the Abound side
  have hq : (2 - τ ^ 2) / Real.sqrt 2 = 2 * ((2 - τ ^ 2) / (2 * Real.sqrt 2)) := by
    field_simp
  have hroot : Real.sqrt (1 - ((2 - τ ^ 2) / Real.sqrt 2) ^ 2)
      = Real.sqrt 2 * Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    rw [div_pow, hs2]; ring
  generalize hR : (2 - τ ^ 2) / (2 * Real.sqrt 2) = r at hr0 hrs hq
  generalize hS : Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) = s at hrs hroot
  have hs0 : 0 ≤ s := hS ▸ Real.sqrt_nonneg _
  have hRHS : Abound ((2 - τ ^ 2) / Real.sqrt 2) = 3 * r / 2 + 3 * s / 8 := by
    unfold Abound
    rw [hroot, hq]
    field_simp
    ring
  rw [hRHS]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 + 1 := ⟨n - 6, by omega⟩
  set c : ℕ → ℝ := fun k => if k < 4 then r else if k < 6 then s else 0 with hc
  have hK : K (m + 1 + 1 + 1 + 1 + 1 + 1) (sixProfile (m + 1 + 1 + 1 + 1 + 1 + 1) τ) =
      ((2 : ℝ) ^ (m + 1 + 1 + 1 + 1 + 1 + 1))⁻¹ *
        ∑ ε : Fin (m + 1 + 1 + 1 + 1 + 1 + 1) → Bool,
          |0 + ∑ i, (if ε i then (1 : ℝ) else -1) * c (0 + i.val)| := by
    unfold K
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sixProfile, hc, zero_add, hR, hS]
  rw [hK]
  have hbase : ∀ a : ℝ, ∑ ε : Fin m → Bool,
      |a + ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * c (0 + 1 + 1 + 1 + 1 + 1 + 1 + i.val)|
        = 2 ^ m * |a| :=
    sixK_base m (0 + 1 + 1 + 1 + 1 + 1 + 1) c (by intro i; simp only [hc]; rw [if_neg (by omega), if_neg (by omega)])
  simp only [sixK_peel, hbase]
  simp only [hc]
  norm_num
  rw [abs_of_nonneg (show (0:ℝ) ≤ r + r + r + r + s + s by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r + r + r by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r + r + r - s - s by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r + s + s by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r by linarith), abs_of_nonneg (show (0:ℝ) ≤ r + r - s - s by linarith), abs_of_nonneg (show (0:ℝ) ≤ s + s by linarith), abs_of_nonpos (show -s - s ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r + s + s ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r - s - s ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r - r - r + s + s ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r - r - r ≤ (0:ℝ) by linarith), abs_of_nonpos (show -r - r - r - r - s - s ≤ (0:ℝ) by linarith)]
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]
  field_simp
  ring
