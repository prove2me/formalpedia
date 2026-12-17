-- Prove2me | solution 1 for AnonPricingLarge.equation_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:14:27.465189+00:00
-- url     : https://prove2.me/submissions/0878f84c-d96a-4091-bbe9-ef458074422d

import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open AnonPricingLarge
open scoped BigOperators
noncomputable section

private def mass (x : ℝ) (t : ℕ) := Real.exp (-x) * x ^ t / t.factorial

private lemma mass_step (x : ℝ) (t : ℕ) :
    (t + 1 : ℝ) * mass x (t+1) = x * mass x t := by
  simp [mass, Nat.factorial_succ, pow_succ]
  field_simp

private lemma mass_deriv_zero (x : ℝ) : HasDerivAt (fun z => mass z 0) (-mass x 0) x := by
  simpa [mass] using ((hasDerivAt_id x).neg.exp)

private lemma deriv_succ (x : ℝ) (t : ℕ) :
    HasDerivAt (fun z => mass z (t+1)) (mass x t - mass x (t+1)) x := by
  have hd := (((hasDerivAt_id x).neg.exp).mul (hasDerivAt_pow (t+1) x)).div_const ((t+1).factorial : ℝ)
  convert hd using 1 <;> first | rfl | (simp [mass, Nat.factorial_succ, pow_succ] <;> field_simp <;> ring)

private lemma dsum (x a : ℝ) (j : ℕ) :
    HasDerivAt (fun z => ∑ t ∈ Finset.range (j+1), (a-t) * mass z t)
      (-(∑ t ∈ Finset.range j, mass x t) - (a-j) * mass x j) x := by
  induction j with
  | zero => simpa using (mass_deriv_zero x).const_mul a
  | succ j ih =>
    simp only [Finset.sum_range_succ (n := j+1)]
    convert ih.add ((deriv_succ x j).const_mul (a-((j+1:ℕ):ℝ))) using 1 <;> first | rfl | (simp [Finset.sum_range_succ, Nat.cast_succ] <;> ring)

private lemma repr_mean (k : ℕ) (x : ℝ) : poissonMinMean k x =
    k - ∑ t ∈ Finset.range k, ((k:ℝ)-t) * mass x t := by
  simp [poissonMinMean, mass, mul_div_assoc, mul_assoc]

private lemma strict_mean (k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (poissonMinMean k) (Set.Ioi 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd (x : ℝ) : HasDerivAt (poissonMinMean (j+1))
      ((∑ t ∈ Finset.range j, mass x t) + mass x j) x := by
    simp_rw [funext (repr_mean (j+1))]
    convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ] <;> ring)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x).deriv]
  unfold mass
  positivity

private lemma sum_diag (x : ℝ) (j : ℕ) :
    ∑ t ∈ Finset.range (j+1), (x-t) * mass x t = x * mass x j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, ← mass_step x j]
    push_cast
    ring

private lemma beta_eq (k : ℕ) (hk : 1 ≤ k) (hm : 0 < poissonMinMean k k)
    (hlt : poissonMinMean k k < k) :
    betaStar k = 1 / poissonMinMean k k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmono := (strict_mean k hk).injOn
  have single (x l : ℝ) (hl : 0 < l) (he : poissonMinMean k l = 1/x) :
      lamStar k x = l := by
    unfold lamStar
    have hh : {z : ℝ | 0 < z ∧ poissonMinMean k z = 1/x} = {l} := by
      ext z
      exact ⟨fun hz => hmono hz.1 hl (hz.2.trans he.symm), fun hz => by
        obtain rfl : z = l := hz
        exact ⟨hl,he⟩⟩
    rw [hh, csInf_singleton]
  unfold betaStar
  have hh : {x : ℝ | 1 / (k:ℝ) < x ∧ DStar k x = Real.exp (-(k:ℝ))} =
      {1 / poissonMinMean k k} := by
    ext x
    constructor
    · rintro ⟨_,hx⟩
      have he : lamStar k x = k := neg_injective (Real.exp_injective hx)
      by_cases h : ∃ z : ℝ, 0 < z ∧ poissonMinMean k z = 1/x
      · obtain ⟨z,hz,heq⟩ := h
        have : z = k := (single x z hz heq).symm.trans he
        subst z
        simp [heq]
      · have hz : {z : ℝ | 0 < z ∧ poissonMinMean k z = 1/x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z hz => h ⟨z,hz⟩)
        unfold lamStar at he
        rw [hz, Real.sInf_empty] at he
        linarith
    · intro hx
      obtain rfl : x = 1 / poissonMinMean k k := hx
      refine ⟨one_div_lt_one_div_of_lt hm hlt, ?_⟩
      rw [DStar, single _ (k:ℝ) hk' (by simp)]
  rw [hh, csInf_singleton]

private lemma stirling_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ)^k / (k.factorial * Real.exp k) ≤ 1 / Real.sqrt (2 * Real.pi * k) ∧
    0 < 1 - 1 / Real.sqrt (2 * Real.pi * k) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 < Real.sqrt (2 * Real.pi * k) := by
    apply (Real.lt_sqrt (by norm_num)).2
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hkr (by positivity : 0 ≤ 2 * Real.pi)]
  have hfac := Stirling.le_factorial_stirling k
  rw [div_pow, ← Real.exp_nat_mul, mul_one] at hfac
  have he := Real.exp_pos (k : ℝ)
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hb : (k : ℝ)^k / (k.factorial * Real.exp k) ≤ 1 / Real.sqrt (2 * Real.pi * k) := by
    apply (div_le_div_iff₀ (mul_pos hf he) (by linarith)).2
    rw [← mul_div_assoc, div_le_iff₀ he] at hfac
    linarith
  have hd : 0 < 1 - 1 / Real.sqrt (2 * Real.pi * k) := by
    have := (div_lt_one (by linarith : 0 < Real.sqrt (2 * Real.pi * k))).2 hs
    linarith
  exact ⟨hb,hd⟩

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    betaStar k = (1 / (k : ℝ)) / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ∧
    (1 / (k : ℝ)) / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ≤
      (1 / (k : ℝ)) / (1 - 1 / Real.sqrt (2 * Real.pi * k)) := by

  obtain ⟨hb, hd⟩ := stirling_bound k hk
  refine ⟨?_, div_le_div_of_nonneg_left (by positivity) hd (by linarith)⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm : poissonMinMean k k = k * (1 - (k:ℝ)^k / (k.factorial * Real.exp k)) := by
    rw [repr_mean]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [sum_diag, ← mass_step]
    simp only [Nat.succ_eq_add_one, mass, Nat.cast_add, Nat.cast_one, Real.exp_neg]
    ring
  have hpos : 0 < 1 - (k:ℝ)^k / (k.factorial * Real.exp k) := by linarith
  rw [beta_eq k hk (hm ▸ mul_pos hk' hpos) (by
    rw [hm]; exact mul_lt_of_lt_one_right hk' (sub_lt_self _ (by positivity))), hm]
  rw [div_div]
