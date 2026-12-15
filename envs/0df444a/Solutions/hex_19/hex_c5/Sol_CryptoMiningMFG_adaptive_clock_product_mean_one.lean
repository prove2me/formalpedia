-- Prove2me | solution 1 for CryptoMiningMFG.adaptive_clock_product_mean_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:45:23.427366+00:00
-- url     : https://prove2.me/submissions/9ccfa3df-2778-4d6f-94c9-007b38749c80

import Mathlib
import Definitions.hex_4f.hex_fb.Def_CryptoMiningMFG_RewardProcess

open MeasureTheory ProbabilityTheory Set CryptoMiningMFG
open scoped ENNReal

private noncomputable def weight (z h e : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if e ≤ h then z * Real.exp ((1-z)*e) else Real.exp ((1-z)*h))

private theorem measurable_weight (z : ℝ) : Measurable (fun p : ℝ × ℝ => weight z p.1 p.2) := by
  unfold weight
  apply ENNReal.measurable_ofReal.comp
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) (by fun_prop)

private theorem normalize_clock (z h : ℝ) (hz : 0 < z) (hh : 0 ≤ h) :
    ∫⁻ e, weight z h e ∂expMeasure 1 = 1 := by
  have hm : Measurable (weight z h) := (measurable_weight z).comp (measurable_const.prodMk measurable_id)
  have hit : (∫⁻ e in Iic h, weight z h e ∂expMeasure 1) = ENNReal.ofReal (1 - Real.exp (-(z*h))) := by
    change (∫⁻ e in Iic h, weight z h e ∂volume.withDensity (exponentialPDF 1)) = _
    have md : Measurable (exponentialPDF 1) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ md hm measurableSet_Iic]
    rw [setLIntegral_congr_fun measurableSet_Iic (g := exponentialPDF z) ?_,
      lintegral_exponentialPDF_eq_antiDeriv hz,if_pos hh]
    intro e he
    change exponentialPDF 1 e * weight z h e = exponentialPDF z e
    by_cases hp : 0 ≤ e
    · rw [exponentialPDF_of_nonneg hp,exponentialPDF_of_nonneg hp,weight,if_pos (mem_Iic.mp he),
        one_mul,one_mul,← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [mul_left_comm,← Real.exp_add]
      congr 2
      ring
    · simp [exponentialPDF_of_neg (lt_of_not_ge hp)]
  have survival : expMeasure 1 (Ioi h) = ENNReal.ofReal (Real.exp (-h)) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change (expMeasure 1).real (Ioi h) = _
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,← cdf_eq_real,
      cdf_expMeasure_eq one_pos,if_pos hh,one_mul]
    ring
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := h)),hit,compl_Iic,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => ENNReal.ofReal (Real.exp ((1-z)*h)))
      (fun e he => by simp [weight,not_le.mpr (mem_Ioi.mp he)]),
    setLIntegral_const,survival,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  rw [show (1-z)*h + -h = -(z*h) by ring,← ENNReal.ofReal_add
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz.le hh)))) (Real.exp_pos _).le]
  simp

private abbrev prefixClocks (n : ℕ) (E : ℕ → ℝ) : Fin n → ℝ := fun i => E i.val

private theorem fresh_clock (n : ℕ) : IndepFun (prefixClocks n) (fun E : ℕ → ℝ => E n) clockLaw := by
  let S := Finset.range n
  let T : Finset ℕ := {n}
  have dis : Disjoint S T := by simp [S,T]
  have hi : iIndepFun (fun (j : ℕ) (E : ℕ → ℝ) => E j) clockLaw :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (e : ℝ) => e) (fun _ => measurable_id)
  have pair := hi.indepFun_finset S T dis (fun _ => measurable_pi_apply _)
  let read (p : S → ℝ) (j : Fin n) := p ⟨j, Finset.mem_range.mpr j.isLt⟩
  let last (p : T → ℝ) := p ⟨n,by simp [T]⟩
  exact pair.comp (φ := read) (ψ := last) (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
    (measurable_pi_apply _)

private theorem condition_clock (z : ℝ) (hz : 0 < z) (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞)
    (h : (Fin n → ℝ) → ℝ) (mf : Measurable f) (mh : Measurable h) (hn : ∀ p, 0 ≤ h p) :
    (∫⁻ E, f (prefixClocks n E) * weight z (h (prefixClocks n E)) (E n) ∂clockLaw) =
      ∫⁻ E, f (prefixClocks n E) ∂clockLaw := by
  let _ : IsProbabilityMeasure clockLaw := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi fun _ : ℕ => expMeasure 1))
  let F (p : (Fin n → ℝ) × ℝ) := f p.1 * weight z (h p.1) p.2
  have mF : Measurable F := (mf.comp measurable_fst).mul
    ((measurable_weight z).comp ((mh.comp measurable_fst).prodMk measurable_snd))
  have ma : Measurable (prefixClocks n) := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have mb : Measurable (fun E : ℕ → ℝ => E n) := measurable_pi_apply n
  have law := (fresh_clock n).map_prod_eq_prod_map_map ma.aemeasurable mb.aemeasurable
  have marginal : clockLaw.map (fun E : ℕ → ℝ => E n) = expMeasure 1 :=
    Measure.infinitePi_map_eval _ _
  change (∫⁻ E, F (prefixClocks n E,E n) ∂clockLaw) = _
  rw [← lintegral_map mF (ma.prodMk mb),law,marginal,lintegral_prod F mF.aemeasurable,
    ← lintegral_map mf ma]
  apply lintegral_congr
  intro p
  change (∫⁻ e, f p * weight z (h p) e ∂expMeasure 1) = f p
  have mw : Measurable (weight z (h p)) := (measurable_weight z).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ mw,
    normalize_clock z (h p) hz (hn p),mul_one]

theorem solution (z : ℝ) (hz : 0 < z) (h : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (mh : ∀ j, Measurable (h j)) (hn : ∀ j p, 0 ≤ h j p) (N : ℕ) :
    (∫⁻ E : ℕ → ℝ, ∏ j ∈ Finset.range N, ENNReal.ofReal
      (if E j ≤ h j (fun i => E i.val) then z * Real.exp ((1-z)*E j)
       else Real.exp ((1-z)*h j (fun i => E i.val))) ∂clockLaw) = 1 := by
  let _ : IsProbabilityMeasure clockLaw := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi fun _ : ℕ => expMeasure 1))
  let W (j : ℕ) (E : ℕ → ℝ) := weight z (h j (prefixClocks j E)) (E j)
  change (∫⁻ E, ∏ j ∈ Finset.range N, W j E ∂clockLaw) = 1
  induction N with
  | zero => simp
  | succ n ih =>
    let extn (p : Fin n → ℝ) (i : ℕ) := if hi : i < n then p ⟨i,hi⟩ else 0
    let f (p : Fin n → ℝ) := ∏ j ∈ Finset.range n, W j (extn p)
    have me (i : ℕ) : Measurable (fun p => extn p i) := by
      unfold extn; split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const
    have mf : Measurable f := by
      apply Finset.measurable_prod
      intro j _
      exact (measurable_weight z).comp (((mh j).comp (measurable_pi_lambda _ (fun i => me i.val))).prodMk (me j))
    have eq (E : ℕ → ℝ) : f (prefixClocks n E) = ∏ j ∈ Finset.range n, W j E := by
      apply Finset.prod_congr rfl
      intro j hj
      have lt := Finset.mem_range.mp hj
      have ep : prefixClocks j (extn (prefixClocks n E)) = prefixClocks j E := by
        funext i
        simp [prefixClocks,extn,i.isLt.trans lt]
      simp only [W,ep,extn,dif_pos lt,prefixClocks]
    simp_rw [Finset.prod_range_succ,← eq]
    convert (condition_clock z hz n f (h n) mf (mh n) (hn n)).trans _ using 1
    simpa only [eq] using ih
