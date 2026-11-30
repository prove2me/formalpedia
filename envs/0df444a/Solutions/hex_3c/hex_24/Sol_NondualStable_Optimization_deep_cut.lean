-- Prove2me | solution 1 for NondualStable.Optimization.deep_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:40:36.751469+00:00
-- url     : https://prove2.me/submissions/c8ec6005-c61a-492e-95a0-fde1fe6f6044

import Definitions.hex_0c.hex_8d.Def_NondualStable_Optimization_Bundle

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace DeepCutAux

lemma lp_eq {d : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤) (x : Vec d) :
    NondualStable.Optimization.lpNorm p x = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [PiLp.norm_eq_sum (by linarith)]
  rfl

lemma lp_one {d : ℕ} (x : Vec d) : NondualStable.Optimization.lpNorm 1 x = ∑ i, |x i| := by
  rw [lp_eq 1 le_rfl ENNReal.one_ne_top]
  simp

lemma lp_top {d : ℕ} (x : Vec d) :
    NondualStable.Optimization.lpNorm ⊤ x = ⨆ i, |x i| := by
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [PiLp.norm_eq_ciSup]
  rfl

lemma abs_le_lp {d : ℕ} (r : ℝ≥0∞) (hr : 1 ≤ r) (x : Vec d) (i : Fin d) :
    |x i| ≤ NondualStable.Optimization.lpNorm r x := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  simpa using PiLp.norm_apply_le (WithLp.toLp r x) i

lemma lp_smul {d : ℕ} (r : ℝ≥0∞) (hr : 1 ≤ r) (a : ℝ) (x : Vec d) :
    NondualStable.Optimization.lpNorm r (a • x) = |a| * NondualStable.Optimization.lpNorm r x := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  unfold NondualStable.Optimization.lpNorm RegimeDRCVaR.normM
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma one_le_dual (q : ℝ≥0∞) : 1 ≤ dual q := by
  unfold dual
  exact ENNReal.one_le_inv.2 tsub_le_self

lemma dual_top : dual ⊤ = 1 := by simp [dual]

lemma dual_one : dual 1 = ⊤ := by simp [dual]

lemma sgn_mul (t : ℝ) : t * (if 0 ≤ t then 1 else -1) = |t| := by
  split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · rw [mul_neg_one, abs_of_neg (not_le.1 h)]

lemma abs_sgn (t : ℝ) : |(if 0 ≤ t then (1 : ℝ) else -1)| = 1 := by
  split_ifs <;> simp

lemma dot_le_abs {d : ℕ} (g w : Vec d) : dotProduct g w ≤ ∑ i, |g i| * |w i| := by
  unfold dotProduct
  exact Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _

lemma fin_data {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ⊤) :
    dual q ≠ ⊤ ∧ 1 < q.toReal ∧ (dual q).toReal = (1 - (q.toReal)⁻¹)⁻¹ := by
  have ht1 : q⁻¹ < 1 := ENNReal.inv_lt_one.2 hq
  have hpos : 0 < 1 - q⁻¹ := tsub_pos_iff_lt.2 ht1
  refine ⟨ENNReal.inv_ne_top.2 hpos.ne', by simpa using ENNReal.toReal_strict_mono hqt hq, ?_⟩
  unfold dual
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le ht1.le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv]

lemma conj_facts {Q : ℝ} (h1 : 1 < Q) :
    (1 - Q⁻¹)⁻¹.HolderConjugate Q ∧ ((1 - Q⁻¹)⁻¹ - 1) * Q = (1 - Q⁻¹)⁻¹ ∧ 1 < (1 - Q⁻¹)⁻¹ := by
  have hQ : Q ≠ 0 := by positivity
  have hQ1 : Q - 1 ≠ 0 := by linarith
  have hQi : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hQi0 : 0 < Q⁻¹ := by positivity
  have hQ2 : 1 - Q⁻¹ ≠ 0 := by rw [sub_ne_zero]; exact hQi.ne'
  have hr1 : 1 < (1 - Q⁻¹)⁻¹ := (one_lt_inv₀ (by linarith)).2 (by linarith)
  refine ⟨Real.holderConjugate_iff.2 ⟨hr1, by rw [inv_inv]; ring⟩, ?_, hr1⟩
  field_simp
  ring

lemma holder {d : ℕ} (q : ℝ≥0∞) (hq : 1 ≤ q) (g w : Vec d) :
    dotProduct g w ≤ NondualStable.Optimization.lpNorm (dual q) g *
      NondualStable.Optimization.lpNorm q w := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [dual_top, lp_one, Finset.sum_mul]
    refine (dot_le_abs g w).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (abs_le_lp ⊤ le_top w i) (abs_nonneg _)
  rcases hq.eq_or_lt with rfl | hq1
  · rw [dual_one, lp_one, Finset.mul_sum]
    refine (dot_le_abs g w).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (abs_le_lp ⊤ le_top g i) (abs_nonneg _)
  · obtain ⟨hdt, hQ, hr⟩ := fin_data hq1 hqt
    obtain ⟨hc, -, -⟩ := conj_facts hQ
    rw [lp_eq _ (one_le_dual q) hdt, lp_eq q hq hqt, hr]
    exact Real.inner_le_Lp_mul_Lq Finset.univ g w hc

lemma norming {d : ℕ} (hd : 0 < d) (q : ℝ≥0∞) (hq : 1 ≤ q) (g : Vec d) :
    ∃ w : Vec d, NondualStable.Optimization.lpNorm q w ≤ 1 ∧
      NondualStable.Optimization.lpNorm (dual q) g ≤ dotProduct g w := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · refine ⟨fun i => if 0 ≤ g i then 1 else -1, ?_, ?_⟩
    · rw [lp_top]
      exact Real.iSup_le (fun i => (abs_sgn (g i)).le) zero_le_one
    · rw [dual_top, lp_one]
      unfold dotProduct
      exact (Finset.sum_congr rfl fun i _ => (sgn_mul (g i)).symm).le
  rcases hq.eq_or_lt with rfl | hq1
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max (fun i => |g i|)
    refine ⟨fun i => if i = j then (if 0 ≤ g j then 1 else -1) else 0, ?_, ?_⟩
    · rw [lp_one]
      simp only [apply_ite (fun t : ℝ => |t|), abs_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      split_ifs <;> simp
    · rw [dual_one, lp_top]
      unfold dotProduct
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← mul_ite, sgn_mul]
      exact Real.iSup_le hj (abs_nonneg _)
  · obtain ⟨hdt, hQ, hr⟩ := fin_data hq1 hqt
    set Q := q.toReal with hQdef
    obtain ⟨-, hrQ, hr1⟩ := conj_facts hQ
    set r := (1 - Q⁻¹)⁻¹ with hrdef
    have hr0 : 0 < r := by linarith
    have hQ0 : 0 < Q := by linarith
    set S := ∑ i, |g i| ^ r with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    set N := S ^ (1 / r) with hN
    have hNdef : NondualStable.Optimization.lpNorm (dual q) g = N := by
      rw [lp_eq _ (one_le_dual q) hdt, hr]
    rw [hNdef]
    rcases (Real.rpow_nonneg hS0 (1 / r)).eq_or_lt with h0 | hNpos
    · refine ⟨0, ?_, ?_⟩
      · have h00 := lp_smul q hq 0 (0 : Vec d)
        rw [zero_smul, abs_zero, zero_mul] at h00
        rw [h00]; exact zero_le_one
      · rw [dotProduct_zero, hN, ← h0]
    have hNr : N ^ r = S := by rw [hN, one_div, Real.rpow_inv_rpow hS0 hr0.ne']
    refine ⟨fun i => (if 0 ≤ g i then 1 else -1) * |g i| ^ (r - 1) / N ^ (r - 1), ?_, ?_⟩
    · rw [lp_eq q hq hqt, ← hQdef]
      have hterm : ∀ i, |(if 0 ≤ g i then 1 else -1) * |g i| ^ (r - 1) / N ^ (r - 1)| ^ Q =
          |g i| ^ r / N ^ r := by
        intro i
        rw [abs_div, abs_mul, abs_sgn, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
          Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hNpos.le, hrQ]
      simp only [hterm]
      rw [← Finset.sum_div, ← hS, hNr, div_self (by rw [← hNr]; positivity), Real.one_rpow]
    · unfold dotProduct
      have hterm : ∀ i, g i * ((if 0 ≤ g i then 1 else -1) * |g i| ^ (r - 1) / N ^ (r - 1)) =
          |g i| ^ r / N ^ (r - 1) := by
        intro i
        rw [← mul_div_assoc, ← mul_assoc, sgn_mul]
        congr 1
        rw [← Real.rpow_one_add' (abs_nonneg _) (by ring_nf; exact hr0.ne')]
        congr 1; ring
      simp only [hterm]
      rw [← Finset.sum_div, ← hS, ← hNr, ← Real.rpow_sub hNpos, sub_sub_cancel, Real.rpow_one]

end DeepCutAux

theorem solution (d : ℕ) (hd : 0 < d) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hpq : p ≤ q) (G R : ℝ) (hG : 0 < G) (hR : 0 < R)
    (f : Vec d → ℝ) (hf : Objective q G f) (O : Oracle d)
    (hO : ValidOracle p q G R f O) (s : BundleState d)
    (hgap : 0 < (activePhase s).gap) (z : Vec d) (hz : z ∈ ball p R)
    (hnull : high (activePhase s) < f z) (hg : (O s.history z).grad ≠ 0) :
    (⨅ x : {x : Vec d // f z + dotProduct (O s.history z).grad (x - z) ≤ low (activePhase s)},
      ENNReal.ofReal (lpNorm q (z - x.val))) =
        ENNReal.ofReal ((f z - low (activePhase s)) / lpNorm (dual q) (O s.history z).grad) ∧
    (activePhase s).gap / (2 * G) ≤
      (f z - low (activePhase s)) / lpNorm (dual q) (O s.history z).grad := by
  have hq : 1 ≤ q := hp.trans hpq
  have hNG : NondualStable.Optimization.lpNorm (dual q) (O s.history z).grad ≤ G :=
    (hO s.history z hz).2.1
  have hc : (activePhase s).gap / 2 < f z - low (activePhase s) := by
    unfold high at hnull; unfold low; linarith
  have hc0 : 0 < f z - low (activePhase s) := by linarith
  have hN0 : 0 < NondualStable.Optimization.lpNorm (dual q) (O s.history z).grad := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    exact lt_of_lt_of_le (abs_pos.2 hi) (DeepCutAux.abs_le_lp _ (DeepCutAux.one_le_dual q) _ i)
  have hmem : ∀ x : Vec d, f z + dotProduct (O s.history z).grad (x - z) ≤ low (activePhase s) ↔
      f z - low (activePhase s) ≤ dotProduct (O s.history z).grad (z - x) := by
    intro x
    rw [dotProduct_sub, dotProduct_sub]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw1, hwN⟩ := DeepCutAux.norming hd q hq (O s.history z).grad
    set g := (O s.history z).grad with hgdef
    set c := f z - low (activePhase s) with hcdef
    set N := NondualStable.Optimization.lpNorm (dual q) g with hNdef
    have hzx : z - (z - (c / N) • w) = (c / N) • w := sub_sub_cancel _ _
    have hx0 : f z + dotProduct g ((z - (c / N) • w) - z) ≤ low (activePhase s) := by
      rw [hmem, hzx, dotProduct_smul, smul_eq_mul]
      calc c = c / N * N := by field_simp
        _ ≤ c / N * dotProduct g w := mul_le_mul_of_nonneg_left hwN (by positivity)
    apply le_antisymm
    · refine (iInf_le _ ⟨_, hx0⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      show NondualStable.Optimization.lpNorm q (z - (z - (c / N) • w)) ≤ c / N
      rw [hzx, DeepCutAux.lp_smul q hq, abs_of_pos (by positivity)]
      calc c / N * NondualStable.Optimization.lpNorm q w ≤ c / N * 1 :=
            mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ = c / N := mul_one _
    · refine le_iInf fun x => ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hN0, mul_comm]
      exact ((hmem x.val).1 x.prop).trans (DeepCutAux.holder q hq g (z - x.val))
  · rw [div_le_div_iff₀ (by positivity) hN0]
    nlinarith
