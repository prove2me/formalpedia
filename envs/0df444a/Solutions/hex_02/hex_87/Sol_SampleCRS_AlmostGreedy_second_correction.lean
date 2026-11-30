-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.second_correction
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:20:05.447283+00:00
-- url     : https://prove2.me/submissions/8fdc8d22-855b-4621-bd29-84c03a883eb5

import Mathlib
import Definitions.hex_fb.hex_92.Def_SampleCRS_AlmostGreedy_experiment
import Definitions.hex_06.hex_3c.Def_SampleCRS_AlmostGreedy_h
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma

namespace Sol_SCRS_second_correction
open SampleCRS.AlmostGreedy

/-- Pointwise identity: `AR_k(d) = [d ≤ k-2] + k·[k-1 ≤ d]/(d+1)`. -/
lemma AR_split (k d : ℕ) (hk : 1 ≤ k) :
    StaticProphetSec.AR k d =
      (if (d : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) +
      (k : ℝ) * (if k - 1 ≤ d then 1 / ((d : ℝ) + 1) else 0) := by
  unfold StaticProphetSec.AR
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases h : (d : ℤ) ≤ (k : ℤ) - 2
  · have h2 : ¬ (k - 1 ≤ d) := by omega
    rw [if_pos h, if_neg h2]
    have : (d : ℝ) + 1 ≤ k := by
      have : d + 1 ≤ k := by omega
      exact_mod_cast this
    rw [min_eq_left ((one_le_div hd).mpr this)]
    ring
  · have h2 : k - 1 ≤ d := by omega
    rw [if_neg h, if_pos h2]
    have : (k : ℝ) ≤ (d : ℝ) + 1 := by
      have : k ≤ d + 1 := by omega
      exact_mod_cast this
    rw [min_eq_right ((div_le_one hd).mpr this)]
    field_simp
    ring

lemma activationE_add_smul {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) (c : ℝ) :
    activationE p (fun X => f X + c * g X) = activationE p f + c * activationE p g := by
  unfold activationE
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  ring

end Sol_SCRS_second_correction

open SampleCRS.AlmostGreedy in
theorem solution (n k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ j, p j = (k : ℝ))
    (i : Fin n) (hi : 0 < p i) :
    activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) =
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) +
      (k : ℝ) * activationE p (fun X => if k - 1 ≤ otherCount X i then
        1 / ((otherCount X i : ℝ) + 1) else 0) ∧
    (k : ℝ) * activationE p (fun X => if k - 1 ≤ otherCount X i then
      1 / ((otherCount X i : ℝ) + 1) else 0) =
      activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) -
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) := by
  have h1 : activationE p (fun X => StaticProphetSec.AR k (otherCount X i)) =
      activationE p (fun X => if (otherCount X i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0) +
      (k : ℝ) * activationE p (fun X => if k - 1 ≤ otherCount X i then
        1 / ((otherCount X i : ℝ) + 1) else 0) := by
    rw [← Sol_SCRS_second_correction.activationE_add_smul]
    congr 1
    funext X
    exact Sol_SCRS_second_correction.AR_split k _ hk
  exact ⟨h1, by rw [h1]; ring⟩
