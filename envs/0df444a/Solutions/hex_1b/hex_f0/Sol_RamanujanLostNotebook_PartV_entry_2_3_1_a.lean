-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.entry_2_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:26:32.429256+00:00
-- url     : https://prove2.me/submissions/8429d09a-1c34-4693-adab-55bc75f3fe7f

import Mathlib
import Definitions.hex_48.hex_30.Def_RamanujanLostNotebook_PartV_shared_mockF3
import Definitions.hex_ac.hex_30.Def_RamanujanLostNotebook_PartV_shared_mockPhi3
import Definitions.hex_f5.hex_f5.Def_RamanujanLostNotebook_PartV_shared_qPochInf
import Definitions.hex_10.hex_3c.Def_RamanujanLostNotebook_PartV_shared_thetaPhi

open RamanujanLostNotebook.PartV

open Filter Topology Finset

noncomputable section

variable {q a : ℂ}

private lemma sq_lt (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by decide)

private lemma shrink (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)

private lemma factor_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - a * q ^ n ≠ 0 := by
  have h := (shrink hq a n).trans_lt ha
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

private lemma poch_step (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) :=
  prod_range_succ _ _

private lemma prod_conv (a : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => 1 - a * q ^ n := by
  simpa only [neg_mul, sub_eq_add_neg] using
    multipliable_one_add_of_summable ((summable_geometric_of_norm_lt_one hq).mul_left (-a)).norm

private lemma poch_lim (a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (qPoch a q) atTop (𝓝 (qPochInf a q)) :=
  (prod_conv a hq).hasProd.tendsto_prod_nat

private lemma prod_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qPochInf a q ≠ 0 := by
  have hn : ∀ n : ℕ, 1 + -a * q ^ n ≠ 0 := by
    simpa only [neg_mul, sub_eq_add_neg] using factor_ne ha hq
  simpa only [qPochInf, neg_mul, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable hn ((summable_geometric_of_norm_lt_one hq).mul_left (-a)).norm

private def invP (q a : ℂ) (n : ℕ) := (qPoch (-a) q n)⁻¹

private lemma inv_step (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (n : ℕ) :
    invP q a n = (1 + a * q ^ n) * invP q a (n + 1) := by
  have hn := factor_ne (show ‖-a‖ < 1 by simpa) hq n
  unfold invP
  rw [poch_step, mul_inv_rev, ← mul_assoc, ← sub_neg_eq_add, ← neg_mul,
    mul_inv_cancel₀ hn, one_mul]

private lemma inv_shift (q : ℂ) (ha : ‖a‖ < 1) (n : ℕ) :
    invP q (a * q) n = (1 + a) * invP q a (n + 1) := by
  have hn : 1 + a ≠ 0 := by
    simpa using factor_ne (show ‖-a‖ < 1 by simpa) ha 0
  have hh : qPoch (-a) q (n + 1) = qPoch (-(a * q)) q n * (1 + a) := by
    unfold qPoch
    rw [prod_range_succ']
    simp [pow_succ', mul_assoc]
  unfold invP
  rw [hh, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

-- Compare all the denominators on the closed parameter disk with (r;r)ₙ, r = ‖q‖.
private lemma inv_bound (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ ‖q‖ → ∀ n, ‖invP q a n‖ ≤ C := by
  let r : ℂ := ‖q‖
  have hr : ‖r‖ < 1 := by simpa [r] using hq
  obtain ⟨C, hC⟩ := ((poch_lim r hr).inv₀ (prod_ne hr hr)).norm.bddAbove_range
  have hb (n : ℕ) : ‖(qPoch r r n)⁻¹‖ ≤ C := hC ⟨n, rfl⟩
  refine ⟨C, (norm_nonneg _).trans (hb 0), fun a ha n => le_trans ?_ (hb n)⟩
  rw [invP, norm_inv, norm_inv]
  have hn : qPoch r r n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => factor_ne hr hr i
  apply inv_anti₀ (norm_pos_iff.mpr hn)
  unfold qPoch
  rw [norm_prod, norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  have hi : ‖q‖ * ‖q‖ ^ i ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans hq.le
  have he : ‖1 - r * r ^ i‖ = 1 - ‖q‖ * ‖q‖ ^ i := by
    rw [show 1 - r * r ^ i = ((1 - ‖q‖ * ‖q‖ ^ i : ℝ) : ℂ) by simp [r],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
  rw [he]
  refine le_trans ?_ (norm_sub_norm_le (1 : ℂ) (-a * q ^ i))
  rw [norm_one, norm_mul, norm_neg, norm_pow]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right ha (by positivity)) _

private def fTerm (q a : ℂ) (n : ℕ) :=
  q ^ (n * (n - 1)) * a ^ n * invP q q n * invP q a n

private def hTerm (q a : ℂ) (n : ℕ) :=
  (-q) ^ (n ^ 2) * invP (q ^ 2) (a * q) n

private def diff (q a : ℂ) := 2 * (∑' n, hTerm q a n) - ∑' n, fTerm q a n

private lemma f_bound (hq : ‖q‖ < 1) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ a : ℂ, ‖a‖ ≤ ‖q‖ → ∀ n, ‖fTerm q a n‖ ≤ b n := by
  obtain ⟨C, hC, hb⟩ := inv_bound hq
  refine ⟨_, ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right C).mul_right C,
    fun a ha n => ?_⟩
  simp only [fTerm, norm_mul, norm_pow]
  refine mul_le_mul (mul_le_mul ?_ (hb q le_rfl n) (norm_nonneg _) (by positivity))
    (hb a ha n) (norm_nonneg _) (by positivity)
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ha n)

private lemma h_bound (hq : ‖q‖ < 1) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ a : ℂ, ‖a‖ ≤ ‖q‖ → ∀ n, ‖hTerm q a n‖ ≤ b n := by
  obtain ⟨C, _, hb⟩ := inv_bound (sq_lt hq)
  refine ⟨_, (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right C, fun a ha n => ?_⟩
  have haq : ‖a * q‖ ≤ ‖q ^ 2‖ := by
    rw [norm_mul, norm_pow, sq]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  rw [hTerm, norm_mul, norm_pow, norm_neg]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) n))
    (hb _ haq n) (norm_nonneg _) (by positivity)

private lemma inv_lim {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0)) (q : ℂ) (n : ℕ) :
    Tendsto (fun k => invP q (u k) n) atTop (𝓝 (invP q 0 n)) := by
  unfold invP qPoch
  refine Tendsto.inv₀ ?_ (by simp)
  exact tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (hu.neg.mul_const (q ^ i))

private lemma diff_lim (hq : ‖q‖ < 1) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ k, ‖u k‖ ≤ ‖q‖) :
    Tendsto (fun k => diff q (u k)) atTop (𝓝 (diff q 0)) := by
  obtain ⟨_, sf, bf⟩ := f_bound hq
  obtain ⟨_, sh, bh⟩ := h_bound hq
  unfold diff
  refine Tendsto.sub (Tendsto.const_mul _ ?_) ?_
  · refine tendsto_tsum_of_dominated_convergence sh (fun n => ?_) (.of_forall fun k => bh _ (hb k))
    have h := hu.mul_const q
    rw [zero_mul] at h
    simp only [hTerm, zero_mul]
    exact (inv_lim h (q ^ 2) n).const_mul _
  · refine tendsto_tsum_of_dominated_convergence sf (fun n => ?_) (.of_forall fun k => bf _ (hb k))
    exact (((hu.pow n).const_mul _).mul_const _).mul (inv_lim hu q n)

-- The two shifts have matching inhomogeneous terms after two steps in f.
private lemma f_shift_term (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (n : ℕ) :
    (1 + a) * fTerm q a n + fTerm q (a * q) n =
      (1 + a) * ((1 + q ^ n) * fTerm q a n - (1 + q ^ (n + 1)) * fTerm q a (n + 1)) := by
  have he : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
    cases n <;> simp
    ring
  unfold fTerm
  rw [inv_shift q ha n, inv_step hq ha n, inv_step hq hq n, he, pow_add,
    Nat.mul_comm 2 n, pow_mul, mul_pow, pow_succ, pow_succ]
  ring

private lemma h_shift_term (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (n : ℕ) :
    (1 + a) * (1 + a * q) * hTerm q a n - hTerm q (a * q ^ 2) n =
      a * (1 + a * q) * (hTerm q a n - hTerm q a (n + 1)) := by
  have haq : ‖a * q‖ < 1 := by simpa using (shrink hq a 1).trans_lt ha
  unfold hTerm
  rw [show a * q ^ 2 * q = a * q * q ^ 2 by ring, inv_shift _ haq n, inv_step (sq_lt hq) haq n,
    show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add, pow_succ (-q) (2 * n),
    pow_mul (-q), neg_sq]
  ring

private lemma telescope {f g : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    (hg : Tendsto g atTop (𝓝 0)) (he : ∀ n, f n = g n - g (n + 1)) : s = g 0 := by
  have h := tendsto_nhds_unique_of_eventuallyEq hf.tendsto_sum_nat
    (tendsto_const_nhds.sub hg (a := g 0)) (by
      apply Eventually.of_forall
      intro n
      simp only [he, sum_range_sub'])
  simpa using h

private lemma f_shift (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) :
    (1 + a) * (∑' n, fTerm q a n) + (∑' n, fTerm q (a * q) n) = 2 * (1 + a) := by
  obtain ⟨_, hs, hb⟩ := f_bound hq
  have h₁ := hs.of_norm_bounded (hb a ha)
  have h₂ := hs.of_norm_bounded (hb (a * q) (by simpa using (shrink hq a 1).trans ha))
  have ht : Tendsto (fun n => (1 + a) * ((1 + q ^ n) * fTerm q a n)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).mul h₁.tendsto_atTop_zero).const_mul (1 + a)
  have h := telescope ((h₁.hasSum.mul_left (1 + a)).add h₂.hasSum) ht (fun n => by
    rw [f_shift_term hq (ha.trans_lt hq), mul_sub])
  simpa [fTerm, invP, qPoch, mul_comm, one_add_one_eq_two] using h

private lemma h_shift (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) :
    (1 + a) * (1 + a * q) * (∑' n, hTerm q a n) - (∑' n, hTerm q (a * q ^ 2) n) =
      a * (1 + a * q) := by
  obtain ⟨_, hs, hb⟩ := h_bound hq
  have h₁ := hs.of_norm_bounded (hb a ha)
  have h₂ := hs.of_norm_bounded (hb _ ((shrink hq a 2).trans ha))
  have ht : Tendsto (fun n => a * (1 + a * q) * hTerm q a n) atTop (𝓝 0) := by
    simpa using h₁.tendsto_atTop_zero.const_mul (a * (1 + a * q))
  have h := telescope ((h₁.hasSum.mul_left ((1 + a) * (1 + a * q))).sub h₂.hasSum) ht (fun n => by
    rw [h_shift_term hq (ha.trans_lt hq), mul_sub])
  simpa [hTerm, invP, qPoch] using h

private lemma diff_shift (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) :
    diff q (a * q ^ 2) = (1 + a) * (1 + a * q) * diff q a := by
  have h := f_shift hq (a := a * q) (by simpa using (shrink hq a 1).trans ha)
  rw [mul_assoc a q q, ← sq q] at h
  unfold diff
  linear_combination (1 + a * q) * f_shift hq ha - h - 2 * h_shift hq ha

private lemma diff_prod (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) :
    diff q 0 = qPochInf (-a) q * diff q a := by
  have step (k : ℕ) : diff q (a * q ^ (2 * k)) = qPoch (-a) q (2 * k) * diff q a := by
    induction k with
    | zero => simp [qPoch]
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ← mul_assoc, diff_shift hq ((shrink hq a _).trans ha), ih,
        poch_step, poch_step, pow_succ q (2 * k)]
      ring
  have ht : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show id k ≤ 2 * k by simp; omega) tendsto_id
  have hz : Tendsto (fun k : ℕ => a * q ^ (2 * k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp ht).const_mul a
  exact tendsto_nhds_unique_of_eventuallyEq (diff_lim hq hz fun k => (shrink hq a _).trans ha)
    (((poch_lim (-a) hq).comp ht).mul_const (diff q a)) (.of_forall step)

private lemma diff_zero (hq : ‖q‖ < 1) : diff q 0 = thetaPhi (-q) := by
  have hs : Summable (fun n : ℕ => (-q) ^ (n ^ 2)) := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hq).of_norm_bounded fun n => ?_
    rw [norm_pow, norm_neg]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) n)
  have hi : Summable fun n : ℤ => (-q) ^ (n.natAbs ^ 2) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa only [Int.natAbs_natCast] using hs
    · simpa only [Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast] using
        (summable_nat_add_iff 1).mpr hs
  have h := hi.hasSum.nat_add_neg.tsum_eq
  simp only [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0),
    pow_zero, hs.tsum_add hs] at h
  have hf : (∑' n, fTerm q 0 n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [fTerm, invP, qPoch]
    · intro n hn
      simp [fTerm, zero_pow hn]
  unfold diff thetaPhi
  rw [hf]
  simp only [hTerm, invP, zero_mul, neg_zero, qPoch, sub_zero, prod_const_one, inv_one, mul_one]
  linear_combination h

private lemma sq_exp (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
  cases n <;> simp
  ring

private lemma diff_pos (q : ℂ) : diff q q = 2 * mockPhi3 (-q) - mockF3 q := by
  have hf : (∑' n, fTerm q q n) = mockF3 q := by
    apply tsum_congr
    intro n
    rw [fTerm, invP, sq_exp, pow_add, div_eq_mul_inv, ← inv_pow]
    ring
  unfold diff mockPhi3
  rw [hf, neg_sq]
  congr 2
  apply tsum_congr
  intro n
  rw [hTerm, invP, ← sq q, div_eq_mul_inv]

-- At a = -q the two summands coincide. Their sum is Euler's product (q;q²)∞.
private lemma poch_sign (q : ℂ) (n : ℕ) :
    qPoch q q n * qPoch (-q) q n = qPoch (q ^ 2) (q ^ 2) n := by
  unfold qPoch
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  ring

private lemma diff_neg (q : ℂ) : diff q (-q) = ∑' n, hTerm q (-q) n := by
  have ht : fTerm q (-q) = hTerm q (-q) := by
    funext n
    unfold fTerm hTerm invP
    rw [neg_neg, neg_mul, neg_neg, ← sq q, ← poch_sign, mul_inv_rev, sq_exp,
      pow_add, n.even_mul_pred_self.neg_pow]
    ring
  unfold diff
  rw [ht]
  ring

private lemma euler_coeff (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - (q ^ 2) ^ (n + 1)) * hTerm q (-q) (n + 1) =
      -q * hTerm q (-q) n * (q ^ 2) ^ n := by
  have hi := inv_step (sq_lt hq) (a := -(q ^ 2)) (by simpa using sq_lt hq) n
  unfold hTerm
  rw [neg_mul q q, ← sq q, hi, show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring,
    pow_add (-q), pow_succ (-q) (2 * n), pow_mul (-q), neg_sq, pow_succ (q ^ 2)]
  ring

private lemma euler (hq : ‖q‖ < 1) : diff q (-q) = qPochInf q (q ^ 2) := by
  let f := hTerm q (-q)
  obtain ⟨_, hs, hb⟩ := h_bound hq
  have hf : Summable f := hs.of_norm_bounded (hb (-q) (by simp))
  let E (x : ℂ) := ∑' n, f n * x ^ n
  have hp (x : ℂ) (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖f n * x ^ n‖ ≤ ‖f n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have hq₂ := sq_lt hq
  have hb' (k : ℕ) : ‖(q ^ 2) ^ k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hq₂.le
  have step (x : ℂ) (hx : ‖x‖ ≤ 1) : E x - E (x * q ^ 2) = -q * x * E (x * q ^ 2) := by
    have hx' : ‖x * q ^ 2‖ ≤ 1 := by simpa using (shrink hq x 2).trans hx
    have h₁ := hf.norm.of_norm_bounded (hp x hx)
    have h₂ := hf.norm.of_norm_bounded (hp _ hx')
    unfold E
    rw [← h₁.tsum_sub h₂, (h₁.sub h₂).tsum_eq_zero_add, pow_zero, pow_zero, sub_self,
      zero_add, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [mul_pow, mul_pow]
    dsimp only [f]
    linear_combination x ^ (n + 1) * euler_coeff hq n
  have iter (k : ℕ) : qPoch q (q ^ 2) k * E ((q ^ 2) ^ k) = ∑' n, f n := by
    induction k with
    | zero => simp [qPoch, E]
    | succ k ih =>
      rw [← ih, pow_succ (q ^ 2) k, poch_step]
      linear_combination -qPoch q (q ^ 2) k * step _ (hb' k)
  have he : Tendsto (fun k : ℕ => E ((q ^ 2) ^ k)) atTop (𝓝 (E 0)) := by
    refine tendsto_tsum_of_dominated_convergence hf.norm (fun n => ?_) (.of_forall fun k => hp _ (hb' k))
    exact ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq₂).pow n).const_mul _
  have h := tendsto_nhds_unique_of_eventuallyEq ((poch_lim q hq₂).mul he)
    (tendsto_const_nhds (x := ∑' n, f n)) (.of_forall iter)
  have h0 : E 0 = 1 := by
    unfold E
    rw [tsum_eq_single 0]
    · simp [f, hTerm, invP, qPoch]
    · intro n hn
      simp [zero_pow hn]
  rw [h0, mul_one] at h
  exact (diff_neg q).trans h.symm

private lemma prod_split (hq : ‖q‖ < 1) :
    qPochInf q (q ^ 2) * qPochInf (q ^ 2) (q ^ 2) = qPochInf q q := by
  have he : (fun i : ℕ => 1 - q * q ^ (2 * i)) = fun i => 1 - q * (q ^ 2) ^ i := by
    funext i
    rw [pow_mul]
  have ho : (fun i : ℕ => 1 - q * q ^ (2 * i + 1)) = fun i => 1 - q ^ 2 * (q ^ 2) ^ i := by
    funext i
    rw [pow_succ' q (2 * i), pow_mul, ← mul_assoc, ← sq q]
  have h := tprod_even_mul_odd (f := fun i => 1 - q * q ^ i)
    (by rw [he]; exact prod_conv q (sq_lt hq))
    (by rw [ho]; exact prod_conv (q ^ 2) (sq_lt hq))
  rw [he, ho] at h
  exact h

private lemma theta_prod (hq : ‖q‖ < 1) :
    thetaPhi (-q) * qPochInf (-q) q = qPochInf q q := by
  have h := diff_prod hq (a := -q) (by simp)
  rw [diff_zero hq, neg_neg, euler hq] at h
  have hp := tendsto_nhds_unique_of_eventuallyEq
    ((poch_lim q hq).mul (poch_lim (-q) hq)) (poch_lim (q ^ 2) (sq_lt hq))
    (.of_forall (poch_sign q))
  rw [h, mul_comm (qPochInf q q), mul_assoc, hp, prod_split hq]

end

theorem solution(q : ℂ) (hq : ‖q‖ < 1) :
    2 * mockPhi3 (-q) - mockF3 q = thetaPhi (-q) ^ 2 / qPochInf q q := by
  have h := diff_prod hq (a := q) le_rfl
  rw [diff_zero hq, diff_pos] at h
  apply (eq_div_iff (prod_ne hq hq)).mpr
  rw [← theta_prod hq, sq, mul_comm (thetaPhi (-q)) (qPochInf (-q) q),
    ← mul_assoc, mul_comm _ (qPochInf (-q) q), ← h]
