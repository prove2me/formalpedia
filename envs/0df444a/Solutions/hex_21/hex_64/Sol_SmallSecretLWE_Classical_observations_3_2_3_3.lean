-- Prove2me | solution 1 for SmallSecretLWE.Classical.observations_3_2_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:19:10.021208+00:00
-- url     : https://prove2.me/submissions/56c17d29-62f5-4489-b44b-f097d00483b4

import Mathlib
import Definitions.hex_1a.hex_96.Def_SmallSecretLWE_Classical_Basic

namespace SmallSecretLWE.Classical.Obs323

lemma cabs_nonneg {q : ℕ} (x : ZMod q) : 0 ≤ cabs x := abs_nonneg _

lemma cabs_add_le {q : ℕ} (x y : ZMod q) : cabs (x + y) ≤ cabs x + cabs y := by
  unfold cabs
  have h := ZMod.natAbs_valMinAbs_add_le x y
  have h2 : |((x + y).valMinAbs : ℝ)| ≤ |((x.valMinAbs + y.valMinAbs : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h
  push_cast at h2
  exact h2.trans (abs_add_le _ _)

lemma linf_add_le {n q : ℕ} (u v : Fin n → ZMod q) : linf (u + v) ≤ linf u + linf v := by
  unfold linf
  rw [← NNReal.coe_add, NNReal.coe_le_coe]
  refine Finset.sup_le fun j _ => ?_
  calc Real.toNNReal (cabs ((u + v) j))
      ≤ Real.toNNReal (cabs (u j)) + Real.toNNReal (cabs (v j)) := by
        rw [← Real.toNNReal_add (cabs_nonneg _) (cabs_nonneg _)]
        exact Real.toNNReal_le_toNNReal (cabs_add_le _ _)
    _ ≤ _ := add_le_add (Finset.le_sup (f := fun j => Real.toNNReal (cabs (u j)))
          (Finset.mem_univ j))
        (Finset.le_sup (f := fun j => Real.toNNReal (cabs (v j))) (Finset.mem_univ j))

lemma cabs_le_linf {n q : ℕ} (u : Fin n → ZMod q) (j : Fin n) : cabs (u j) ≤ linf u := by
  unfold linf
  have := Finset.le_sup (f := fun j => Real.toNNReal (cabs (u j))) (Finset.mem_univ j)
  have h2 : ((Real.toNNReal (cabs (u j)) : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.mpr this
  rwa [Real.coe_toNNReal _ (cabs_nonneg _)] at h2

lemma lpNorm_one {n q : ℕ} (u : Fin n → ZMod q) : lpNorm 1 u = ∑ j, cabs (u j) := by
  simp [lpNorm]

lemma lpNorm_top {n q : ℕ} (u : Fin n → ZMod q) : lpNorm ⊤ u = linf u := by
  simp [lpNorm]

lemma holder_top_one {n q : ℕ} (u v : Fin n → ZMod q) :
    ∑ j, |((u j).valMinAbs : ℝ) * ((v j).valMinAbs : ℝ)| ≤ linf u * ∑ j, cabs (v j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (cabs_le_linf u j) (cabs_nonneg _)

end SmallSecretLWE.Classical.Obs323

open SmallSecretLWE.Classical SmallSecretLWE.Classical.Obs323 in
theorem solution :
    (∀ (n q : ℕ) [NeZero q] (p : ENNReal), 1 ≤ p → ∀ u v : Fin n → ZMod q,
      lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v) ∧
    (∀ (n q : ℕ) [NeZero q] (p p' : ENNReal), 1 ≤ p → 1 ≤ p' → p⁻¹ + p'⁻¹ = 1 →
      ∀ u v : Fin n → ZMod q,
        ∑ j, |((u j).valMinAbs : ℝ) * ((v j).valMinAbs : ℝ)| ≤ lpNorm p u * lpNorm p' v) := by
  refine ⟨fun n q _ p hp u v => ?_, fun n q _ p p' hp hp' hpp' u v => ?_⟩
  · by_cases htop : p = ⊤
    · simp only [lpNorm, htop, if_true]
      exact linf_add_le u v
    simp only [lpNorm, htop, if_false]
    have hr : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono htop hp
      simpa using this
    have hr0 : 0 < p.toReal := by linarith
    calc (∑ j, cabs ((u + v) j) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ j, |cabs (u j) + cabs (v j)| ^ p.toReal) ^ (1 / p.toReal) := by
          gcongr with j
          · exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (cabs_nonneg _) _
          · exact cabs_nonneg _
          · rw [abs_of_nonneg (add_nonneg (cabs_nonneg _) (cabs_nonneg _))]
            exact cabs_add_le _ _
      _ ≤ _ := by
          have := Real.Lp_add_le Finset.univ (fun j => cabs (u j)) (fun j => cabs (v j)) hr
          simpa only [abs_of_nonneg (cabs_nonneg _)] using this
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hp'0 : p' ≠ 0 := (lt_of_lt_of_le zero_lt_one hp').ne'
    by_cases htop : p = ⊤
    · have h1 : p' = 1 := by
        rw [htop, ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] at hpp'
        exact hpp'
      rw [htop, h1, lpNorm_top, lpNorm_one]
      exact holder_top_one u v
    by_cases htop' : p' = ⊤
    · have h1 : p = 1 := by
        rw [htop', ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hpp'
        exact hpp'
      rw [htop', h1, lpNorm_top, lpNorm_one, mul_comm]
      calc ∑ j, |((u j).valMinAbs : ℝ) * ((v j).valMinAbs : ℝ)|
          = ∑ j, |((v j).valMinAbs : ℝ) * ((u j).valMinAbs : ℝ)| := by
            simp only [mul_comm]
        _ ≤ _ := holder_top_one v u
    have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hr' : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono htop' hp'
    have hsum : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
      have := congrArg ENNReal.toReal hpp'
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hp'0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    have hpq : p.toReal.HolderConjugate p'.toReal := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, hsum⟩
      have : 0 < p'.toReal⁻¹ := inv_pos.mpr (by linarith)
      have h2 : p.toReal⁻¹ < 1 := by linarith
      by_contra hc
      rw [not_lt] at hc
      have : 1 ≤ p.toReal⁻¹ := one_le_inv₀ (by linarith) |>.mpr hc
      linarith
    simp only [lpNorm, htop, htop', if_false]
    have := Real.inner_le_Lp_mul_Lq Finset.univ (fun j => cabs (u j)) (fun j => cabs (v j)) hpq
    simp only [abs_of_nonneg (cabs_nonneg _)] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul]; rfl
