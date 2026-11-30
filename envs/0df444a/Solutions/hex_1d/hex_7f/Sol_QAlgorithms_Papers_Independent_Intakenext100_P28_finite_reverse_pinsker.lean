-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P28.finite_reverse_pinsker
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:02:25.758848+00:00
-- url     : https://prove2.me/submissions/166d00e8-a642-46b8-a734-1f6fae0c5966

import Definitions.hex_a2.hex_65.Def_QAlgorithms_Papers_Independent_Intakenext100_P28
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set Filter

open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P28

universe u

attribute [local instance] Classical.propDecidable

theorem aux_scalar (x : ℝ) (hx : 0 ≤ x) : 3 * (x-1)^2 ≤ (2*x+4) * (x * Real.log x - x + 1) := by
  set g : ℝ → ℝ := fun x => (2*x+4) * (x * Real.log x - x + 1) - 3 * (x-1)^2 with hg
  set g' : ℝ → ℝ := fun x => 4 * x * Real.log x + 4 * Real.log x - 8*x + 8 with hg'
  have hc : Continuous g := by
    have : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    fun_prop
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => x * Real.log x - x + 1) (Real.log x) x := by
      have := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).add_const 1
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => 2*x+4) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 4
    have h3 : HasDerivAt (fun x : ℝ => 3*(x-1)^2) (6*(x-1)) x := by
      have := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3
      refine this.congr_deriv ?_
      simp; ring
    refine ((h2.mul h1).sub h3).congr_deriv ?_
    simp only [hg']; ring
  have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt g' (4 * (Real.log x + 1/x - 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => 4 * (x * Real.log x) + 4 * Real.log x - 8*x + 8)
        (4 * (Real.log x + 1) + 4 * x⁻¹ - 8) x := by
      have := ((((Real.hasDerivAt_mul_log hx.ne').const_mul 4).add ((Real.hasDerivAt_log hx.ne').const_mul 4)).sub ((hasDerivAt_id x).const_mul 8)).add_const 8
      refine this.congr_deriv ?_
      simp
    have e : g' = fun x => 4 * (x * Real.log x) + 4 * Real.log x - 8*x + 8 := by
      funext y; simp only [hg']; ring
    rw [e]; refine h1.congr_deriv ?_
    rw [one_div]; ring
  have hmono : MonotoneOn g' (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hd2 x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hd2 x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro x hx
      rw [(hd2 x hx).deriv]
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < x from hx)
      rw [one_div]; linarith
  have g'1 : g' 1 = 0 := by simp [hg']
  have g1 : g 1 = 0 := by simp [hg]
  have : 0 ≤ g x := by
    rcases le_total 1 x with h | h
    · have : MonotoneOn g (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hc.continuousOn
        · rw [interior_Ici]; exact fun y hy => (hd y (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]; intro y hy
          have hy1 : (1:ℝ) < y := hy
          rw [(hd y (by linarith)).deriv, ← g'1]
          exact hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) hy1.le
      have := this (Set.self_mem_Ici) h h
      linarith
    · have : AntitoneOn g (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hc.continuousOn
        · rw [interior_Icc]; exact fun y hy => (hd y hy.1).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro y hy
          rw [(hd y hy.1).deriv, ← g'1]
          exact hmono (Set.mem_Ioi.mpr hy.1) (Set.mem_Ioi.mpr one_pos) hy.2.le
      have := this ⟨hx, h⟩ ⟨by norm_num, le_refl _⟩ h
      linarith
  simp only [hg] at this; linarith

/-- natural log divergence -/
noncomputable def nkl {n : ℕ} (p q : Fin n → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

theorem aux_pinsker {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) : (∑ i, |p i - q i|)^2 ≤ 2 * nkl p q := by
  set f : Fin n → ℝ := fun i => q i * (2 * (p i / q i) + 4) / 3 with hf
  set g : Fin n → ℝ := fun i => q i * ((p i / q i) * Real.log (p i / q i) - p i / q i + 1) with hg
  have key : (∑ i, |p i - q i|)^2 ≤ (∑ i, f i) * (∑ i, g i) := by
    have hfn : ∀ i, 0 ≤ f i := fun i => by
      have := div_nonneg (hp i) (hq i).le
      have := (hq i).le
      simp only [hf]; positivity
    have hle : ∀ i, |p i - q i|^2 ≤ f i * g i := by
      intro i
      have hr := div_nonneg (hp i) (hq i).le
      have h := aux_scalar _ hr
      have e : |p i - q i|^2 = (q i)^2 * (p i / q i - 1)^2 := by
        rw [sq_abs]; have := (hq i).ne'; field_simp
      rw [e]
      simp only [hf, hg]
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ (q i)^2/3 by positivity)
      linear_combination this
    have hgn : ∀ i, 0 ≤ g i := by
      intro i
      refine mul_nonneg (hq i).le ?_
      have hr := div_nonneg (hp i) (hq i).le
      rcases eq_or_lt_of_le hr with h | h
      · rw [← h]; simp
      · have := Real.one_sub_inv_le_log_of_pos h
        have := mul_le_mul_of_nonneg_left this h.le
        rw [mul_sub, mul_inv_cancel₀ h.ne'] at this
        linarith
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hfn i) (fun i _ => hgn i) (fun i _ => hle i)
  have sf : ∑ i, f i = 2 := by
    have : ∀ i, f i = (2 * p i + 4 * q i)/3 := fun i => by
      simp only [hf]; have := (hq i).ne'; field_simp
    simp only [this]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sp, sq]; norm_num
  have sg : ∑ i, g i = nkl p q := by
    have : ∀ i, g i = p i * Real.log (p i / q i) - p i + q i := fun i => by
      simp only [hg]; have := (hq i).ne'; field_simp
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sp, sq]; unfold nkl; ring
  rw [sf, sg] at key; exact key

theorem aux_l2 {n : ℕ} (p q : Fin n → ℝ) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    ∑ i, (p i - q i)^2 ≤ (∑ i, |p i - q i|)^2 / 2 := by
  have s0 : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, sp, sq]; ring
  have b : ∀ i, |p i - q i| ≤ (∑ j, |p j - q j|)/2 := by
    intro i
    have h1 : p i - q i = -∑ j ∈ Finset.univ.erase i, (p j - q j) := by
      have := Finset.add_sum_erase Finset.univ (fun j => p j - q j) (Finset.mem_univ i)
      rw [s0] at this; linarith
    have h2 : |p i - q i| ≤ ∑ j ∈ Finset.univ.erase i, |p j - q j| := by
      conv_lhs => rw [h1, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have := Finset.add_sum_erase Finset.univ (fun j => |p j - q j|) (Finset.mem_univ i)
    linarith
  calc ∑ i, (p i - q i)^2 ≤ ∑ i, |p i - q i| * ((∑ j, |p j - q j|)/2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs, pow_two]
        exact mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem aux_jensen {n : ℕ} (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, w i ≠ 0 → 0 < r i)
    (W M : ℝ) (hW : ∑ i, w i = W) (hM : ∑ i, w i * r i = M) (hW0 : 0 < W) (hM0 : 0 < M) :
    ∑ i, w i * Real.log (r i) ≤ W * Real.log (M / W) := by
  have : ∀ i, w i * Real.log (r i) ≤ w i * Real.log (M/W) + w i * r i * (W/M) - w i := by
    intro i
    by_cases h : w i = 0
    · simp [h]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < r i * (W/M) from mul_pos (hr i h) (div_pos hW0 hM0))
    rw [Real.log_mul (hr i h).ne' (div_pos hW0 hM0).ne'] at h1
    have e : Real.log (W/M) = - Real.log (M/W) := by rw [← Real.log_inv, inv_div]
    rw [e] at h1
    have := mul_le_mul_of_nonneg_left h1 (hw i)
    nlinarith
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hW, hM]
  field_simp; ring

/-- chi square as a second moment -/
theorem aux_chi {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    ∑ i, p i * (p i / q i) = 1 + ∑ i, (p i - q i)^2 / q i := by
  have : ∀ i, (p i - q i)^2 / q i = p i * (p i / q i) - 2 * p i + q i := fun i => by
    have := (hq i).ne'; field_simp; ring
  simp only [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sp, sq]; ring

theorem aux_klchi {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    nkl p q ≤ Real.log (1 + ∑ i, (p i - q i)^2 / q i) := by
  have hm : 0 < 1 + ∑ i, (p i - q i)^2 / q i := by
    have : 0 ≤ ∑ i, (p i - q i)^2 / q i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq i).le
    linarith
  have := aux_jensen p (fun i => p i / q i) hp (fun i h => div_pos (lt_of_le_of_ne (hp i) (Ne.symm h)) (hq i))
    1 _ sp (aux_chi p q hq sp sq) one_pos hm
  simpa [nkl] using this

theorem aux_refine {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (c : ℝ) (hc0 : 0 < c) (hc : ∀ i, c ≤ p i / q i) :
    nkl p q ≤ Real.log (1 + ∑ i, (p i - q i)^2 / q i) - c * nkl q p := by
  have hm : 0 < 1 + ∑ i, (p i - q i)^2 / q i := by
    have : 0 ≤ ∑ i, (p i - q i)^2 / q i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq i).le
    linarith
  set m := 1 + ∑ i, (p i - q i)^2 / q i with hmdef
  have hcq : ∀ i, c * q i ≤ p i := fun i => by
    have := hc i; rwa [le_div_iff₀ (hq i)] at this
  have hc1 : c ≤ 1 := by
    have : ∑ i, c * q i ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => hcq i
    rwa [← Finset.mul_sum, sq, sp, mul_one] at this
  rcases eq_or_lt_of_le hc1 with h1 | h1
  · have e : ∀ i, p i = q i := by
      have hz : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, sp, sq]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
        have := hcq i; rw [h1, one_mul] at this; linarith)).mp hz
      intro i; have := this i (Finset.mem_univ i); linarith
    have e' : p = q := funext e
    have z : nkl q q = 0 := by
      unfold nkl; refine Finset.sum_eq_zero fun i _ => ?_
      rw [div_self (hq i).ne']; simp
    have m1 : m = 1 := by rw [hmdef, e']; simp
    rw [e', z, m1]; simp
  have hmc : 0 < m - c := by
    have : 0 ≤ ∑ i, (p i - q i)^2 / q i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq i).le
    linarith
  have w0 : ∀ i, 0 ≤ p i - c * q i := fun i => by linarith [hcq i]
  have hW : ∑ i, (p i - c * q i) = 1 - c := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sp, sq, mul_one]
  have hM : ∑ i, (p i - c * q i) * (p i / q i) = m - c := by
    have : ∀ i, (p i - c * q i) * (p i / q i) = p i * (p i / q i) - c * p i := fun i => by
      have := (hq i).ne'; field_simp
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sp, aux_chi p q hq sp sq, mul_one]
  have j := aux_jensen _ (fun i => p i / q i) w0 (fun i _ => div_pos (hp i) (hq i)) _ _ hW hM (by linarith) hmc
  have conc : (1-c) * Real.log ((m-c)/(1-c)) ≤ Real.log m := by
    have hx : 0 < (m-c)/(1-c) := div_pos hmc (by linarith)
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr one_pos)
      (show 0 ≤ 1 - c by linarith) hc0.le (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at this
    have e : (1-c) * ((m-c)/(1-c)) + c = m := by
      have : (1-c) ≠ 0 := by linarith
      field_simp; ring
    rwa [e] at this
  have lhs : ∑ i, (p i - c * q i) * Real.log (p i / q i) = nkl p q + c * nkl q p := by
    unfold nkl
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Real.log (q i / p i) = - Real.log (p i / q i) := by rw [← Real.log_inv, inv_div]
    rw [this]; ring
  rw [lhs] at j
  linarith

theorem aux_minq {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) :
    (∀ i, sInf (Set.range q) ≤ q i) ∧ 0 < sInf (Set.range q) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : BddBelow (Set.range q) := (Set.finite_range q).bddBelow
  refine ⟨fun i => csInf_le hb ⟨i, rfl⟩, ?_⟩
  obtain ⟨i, hi⟩ := (Set.range_nonempty q).csInf_mem (Set.finite_range q)
  rw [← hi]; exact hq i

theorem aux_chile {n : ℕ} (p q : Fin n → ℝ) (m : ℝ) (hm : 0 < m) (h : ∀ i, m ≤ q i) :
    ∑ i, (p i - q i)^2 / q i ≤ (∑ i, (p i - q i)^2) / m := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) hm (h i)

theorem aux_finkl {n : ℕ} (b : LogBase) (p q : Fin n → ℝ) : finiteKL b p q = nkl p q / Real.log b.val := by
  unfold finiteKL nkl logB
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Theorem 28: Finite alphabet: D<=log(1+TV^2/(2Qmin)); if Q≪P subtract beta2 TV^2 log e/2 for the tightened bound. Sason--Verdu, arXiv:1508.00335v7, PDF p.50.  -/
theorem _root_.solution
    (b : LogBase) (n : ℕ) (hn : 1 < n) (p q : Fin n → ℝ)
    (hp : FiniteProbabilityLaw p) (hq : FiniteProbabilityLaw q) (hqpos : ∀ i, 0 < q i) :
    finiteKL b p q ≤ logB b (1 + finiteTV p q ^ 2 / (2 * minReferenceMass q)) ∧
    ((∀ i, 0 < p i) → finiteKL b p q ≤ logB b (1 + finiteTV p q ^ 2 / (2 * minReferenceMass q)) -
      finiteBeta2 p q * logBaseE b / 2 * finiteTV p q ^ 2)  := by
  obtain ⟨hp0, sp⟩ := hp
  obtain ⟨hq0, sq⟩ := hq
  have hlb : 0 < Real.log b.val := Real.log_pos b.one_lt
  have hmin := aux_minq (by omega : 0 < n) q hqpos
  have eE : logBaseE b = 1 / Real.log b.val := rfl
  rw [show minReferenceMass q = sInf (Set.range q) from rfl]
  set m := sInf (Set.range q) with hm
  have h1 := aux_chile p q m hmin.2 hmin.1
  have hchi0 : 0 ≤ ∑ i, (p i - q i)^2 / q i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hqpos i).le
  have hk := aux_klchi p q hp0 hqpos sp sq
  have hl2 := aux_l2 p q sp sq
  have hlog : Real.log (1 + ∑ i, (p i - q i)^2 / q i) ≤ Real.log (1 + finiteTV p q ^ 2 / (2 * m)) := by
    refine Real.log_le_log (by linarith) ?_
    have : (∑ i, (p i - q i)^2) / m ≤ finiteTV p q ^ 2 / (2 * m) := by
      have := div_le_div_of_nonneg_right hl2 hmin.2.le
      refine this.trans (le_of_eq ?_)
      unfold finiteTV; ring
    linarith
  rw [aux_finkl, eE]
  constructor
  · have := div_le_div_of_nonneg_right (hk.trans hlog) hlb.le
    exact this
  · intro hpp
    have hb2 : (∀ i, finiteBeta2 p q ≤ p i / q i) ∧ 0 < finiteBeta2 p q :=
      aux_minq (by omega : 0 < n) (fun i => p i / q i) (fun i => div_pos (hpp i) (hqpos i))
    have hr := aux_refine p q hpp hqpos sp sq _ hb2.2 hb2.1
    have hpk := aux_pinsker q p (fun i => (hq0 i)) hpp sq sp
    have esym : ∑ i, |q i - p i| = ∑ i, |p i - q i| := Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
    rw [esym] at hpk
    have : nkl p q ≤ Real.log (1 + finiteTV p q ^ 2 / (2 * m)) - finiteBeta2 p q / 2 * finiteTV p q ^ 2 := by
      have : finiteTV p q ^ 2 / 2 ≤ nkl q p := by unfold finiteTV; linarith
      have := mul_le_mul_of_nonneg_left this hb2.2.le
      linarith
    have := div_le_div_of_nonneg_right this hlb.le
    refine this.trans (le_of_eq ?_)
    unfold logB; ring


end QAlgorithms.Papers.Independent.Intakenext100.P28

end

