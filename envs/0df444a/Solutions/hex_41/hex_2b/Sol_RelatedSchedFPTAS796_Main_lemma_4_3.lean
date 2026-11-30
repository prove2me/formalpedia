-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:14:04.986765+00:00
-- url     : https://prove2.me/submissions/3c613254-54a7-45c8-beb4-50d647ca2be6

import Definitions.hex_0a.hex_b5.Def_RelatedSchedFPTAS796_Main_RandomPartition

set_option autoImplicit false

open RelatedSchedFPTAS796.Main

private theorem partitionProb_eq {N k : ℕ} (E : (Fin N → Fin k) → Prop) [DecidablePred E] :
    partitionProb N k E = ((Finset.univ.filter E).card : ℝ) / (k : ℝ) ^ N := by
  unfold partitionProb
  have h := Finset.filter_congr_decidable Finset.univ E (Classical.decPred E)
  exact congrArg (fun s : Finset (Fin N → Fin k) => (s.card : ℝ) / (k : ℝ) ^ N) h

private theorem partitionMoment {N k : ℕ} (hk : 0 < k) (Y : Finset (Fin N)) (j : Fin k) :
    (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) / (k : ℝ) ^ N ≤
      (2 : ℝ) ^ ((3 / 2 : ℝ) * (Y.card : ℝ) / k) := by
  classical
  let w (i : Fin N) (c : Fin k) : ℝ := if i ∈ Y ∧ c = j then 2 else 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hprod (f : Fin N → Fin k) : ∏ i, w i (f i) = (2 : ℝ) ^ partCount f Y j := by
    have hf : (Finset.univ.filter (fun i => i ∈ Y ∧ f i = j)) = Y.filter (fun i => f i = j) := by
      ext i
      simp
    simp [w, Finset.prod_ite, hf, partCount]
  have hw (i : Fin N) : (∑ c, w i c) = k * (if i ∈ Y then (1 + 1 / (k : ℝ)) else 1) := by
    by_cases hi : i ∈ Y
    · have hw' (c : Fin k) : w i c = 1 + if c = j then 1 else 0 := by
        by_cases h : c = j <;> simp [w, hi, h] <;> norm_num
      simp [hw', hi, Finset.sum_add_distrib, mul_add, hkR.ne']
    · simp [w, hi]
  have hvalue : (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) =
      (k : ℝ) ^ N * (1 + 1 / (k : ℝ)) ^ Y.card := by
    simp_rw [← hprod]
    rw [← Fintype.prod_sum, Finset.prod_congr rfl (fun i _ => hw i), Finset.prod_mul_distrib]
    simp [Finset.prod_const]
  rw [hvalue, mul_div_cancel_left₀ _ (pow_ne_zero _ hkR.ne')]
  calc
    (1 + 1 / (k : ℝ)) ^ Y.card ≤ Real.exp (1 / k) ^ Y.card :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))) _
    _ = Real.exp ((Y.card : ℝ) / k) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (Y.card : ℝ) / k) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      have hlog : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm : 0 ≤ (Y.card : ℝ) / k := by positivity
      calc
        (Y.card : ℝ) / k = (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (Y.card : ℝ) / k) := by ring
        _ ≤ Real.log 2 * ((3 / 2 : ℝ) * (Y.card : ℝ) / k) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)

private theorem partitionBound {N k : ℕ} (hk : 0 < k) (q t a : ℝ) (Y : Finset (Fin N))
    (hmoment : ∀ j : Fin k, (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) / (k : ℝ) ^ N ≤
        (2 : ℝ) ^ a)
    (hqk : 0 < (k : ℝ) / q) (ht : a + Real.logb 2 ((k : ℝ) / q) ≤ t) :
    1 - q ≤ partitionProb N k (fun f => ∀ j, (partCount f Y j : ℝ) ≤ t) := by
  classical
  let good (f : Fin N → Fin k) : Prop := ∀ j, (partCount f Y j : ℝ) ≤ t
  let bad := Finset.univ.filter (fun f => ¬ good f)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  have htotal : (Finset.univ.filter good).card + bad.card = k ^ N := by
    simpa [bad, Fintype.card_fun] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N → Fin k))) good)
  have hcount (f : Fin N → Fin k) : (if ¬ good f then (2 : ℝ) ^ t else 0) ≤
      ∑ j : Fin k, (2 : ℝ) ^ partCount f Y j := by
    by_cases hf : good f
    · rw [if_neg (not_not.mpr hf)]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    · rw [if_pos hf]
      change ¬ (∀ j, (partCount f Y j : ℝ) ≤ t) at hf
      push Not at hf
      obtain ⟨j, hj⟩ := hf
      trans (2 : ℝ) ^ partCount f Y j
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj.le
      · exact Finset.single_le_sum (f := fun j => (2 : ℝ) ^ partCount f Y j)
          (fun _ _ => by positivity) (Finset.mem_univ j)
  have hs : (bad.card : ℝ) * (2 : ℝ) ^ t ≤ (k : ℝ) * ((k : ℝ) ^ N * (2 : ℝ) ^ a) := by
    calc
      _ = ∑ f : Fin N → Fin k, if ¬ good f then (2 : ℝ) ^ t else 0 := by
        rw [← Finset.sum_filter]
        simp [bad, nsmul_eq_mul]
      _ ≤ ∑ f : Fin N → Fin k, ∑ j : Fin k, (2 : ℝ) ^ partCount f Y j :=
        Finset.sum_le_sum (fun f _ => hcount f)
      _ = ∑ j : Fin k, ∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j := Finset.sum_comm
      _ ≤ ∑ _j : Fin k, (k : ℝ) ^ N * (2 : ℝ) ^ a := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        simpa [mul_comm] using (div_le_iff₀ (pow_pos hkR N)).mp (hmoment j)
      _ = _ := by simp [nsmul_eq_mul]
  have hcompare : (k : ℝ) * (2 : ℝ) ^ a ≤ q * (2 : ℝ) ^ t := by
    have hq : 0 < q := (div_pos_iff.mp hqk).resolve_right (fun h => hkR.not_gt h.1) |>.2
    have hh := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) ht
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hqk] at hh
    calc
      _ = q * ((2 : ℝ) ^ a * ((k : ℝ) / q)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hq.le
  have hbad : (bad.card : ℝ) ≤ q * (k : ℝ) ^ N := by
    apply le_of_mul_le_mul_right _ hkt
    calc
      _ ≤ (k : ℝ) ^ N * ((k : ℝ) * (2 : ℝ) ^ a) := by convert hs using 1; ring
      _ ≤ (k : ℝ) ^ N * (q * (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hcompare (by positivity)
      _ = _ := by ring
  have htotalR : ((Finset.univ.filter good).card : ℝ) + bad.card = (k : ℝ) ^ N := by
    exact_mod_cast htotal
  have hprob : 1 - q ≤ ((Finset.univ.filter good).card : ℝ) / (k : ℝ) ^ N := by
    apply (le_div_iff₀ (pow_pos hkR N)).2
    nlinarith
  rw [partitionProb_eq]
  exact hprob

theorem solution (N k : ℕ) (hk : 0 < k) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (Y : Finset (Fin N)) (hY : 3 * k * Real.logb 2 (k / q) ≤ Y.card) :
    1 - q ≤ partitionProb N k
      (fun f => ∀ j, (partCount f Y j : ℝ) ≤ 2 * Y.card / k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hqk : 0 < (k : ℝ) / q := div_pos hkR hq0
  have hlog : 3 * Real.logb 2 ((k : ℝ) / q) ≤ (Y.card : ℝ) / k := by
    apply (le_div_iff₀ hkR).2
    calc
      3 * Real.logb 2 ((k : ℝ) / q) * k = 3 * k * Real.logb 2 ((k : ℝ) / q) := by ring
      _ ≤ Y.card := hY
  have hmean : 0 ≤ (Y.card : ℝ) / k := by positivity
  refine partitionBound hk q _ (3 / 2 * (Y.card : ℝ) / k) Y (partitionMoment hk Y) hqk ?_
  rw [mul_div_assoc, mul_div_assoc]
  linarith
