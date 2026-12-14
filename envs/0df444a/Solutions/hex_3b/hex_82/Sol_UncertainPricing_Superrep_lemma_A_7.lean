-- Prove2me | solution 1 for UncertainPricing.Superrep.lemma_A_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:58.61709+00:00
-- url     : https://prove2.me/submissions/efd562c9-77ab-4689-9d43-f144746371da

import Mathlib
import Definitions.hex_df.hex_e4.Def_UncertainPricing_Superrep_Setting

open UncertainPricing.Superrep
open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section

variable {T : ℝ} {Ps : Set (Measure (Ω T))}

-- Test a lower semicontinuous majorant on closed subsets of its open superlevel set.
private lemma superlevel_bound {F : Ω T → ℝ≥0∞} (hF : LowerSemicontinuous F)
    {d : ℝ} (hd : 0 < d) {b : ℝ≥0∞}
    (hsmall : capLsc Ps F < ENNReal.ofReal d * b ^ (1 / 2 : ℝ))
    {P : Measure (Ω T)} [IsProbabilityMeasure P] (hP : P ∈ Ps) :
    P {x | ENNReal.ofReal d < F x} ≤ b := by
  let U := {x | ENNReal.ofReal d < F x}
  have hU : IsOpen U := hF.isOpen_preimage _
  apply le_of_not_gt
  intro hb
  obtain ⟨K, hKU, hK, hbK⟩ := hU.exists_lt_isClosed hb
  obtain ⟨u, hu0, hud, hu⟩ := exists_bounded_mem_Icc_of_closed_of_le
    hU.isClosed_compl hK (Set.disjoint_left.mpr fun _ hx hk => hx (hKU hk)) hd.le
  have huF : ∀ x, 0 ≤ u x ∧ ENNReal.ofReal (u x) ≤ F x := by
    intro x
    refine ⟨(hu x).1, ?_⟩
    by_cases hx : x ∈ U
    · exact (ENNReal.ofReal_le_ofReal (hu x).2).trans (le_of_lt hx)
    · have hz : u x = 0 := hu0 hx
      simp [hz]
  apply hsmall.not_ge
  calc
    ENNReal.ofReal d * b ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal d * P K ^ (1 / 2 : ℝ) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hbK.le (by norm_num)) _
    _ = eLpNorm (K.indicator fun _ => d) 2 P := by
      rw [eLpNorm_indicator_const hK.measurableSet (by norm_num) (by norm_num),
        Real.enorm_of_nonneg hd.le]
      norm_num
    _ ≤ eLpNorm (u : Ω T → ℝ) 2 P := by
      apply eLpNorm_mono_enorm
      intro x
      by_cases hx : x ∈ K
      · have he : u x = d := hud hx
        simp [hx, he]
      · simp [hx]
    _ ≤ capCb Ps u := le_iSup₂_of_le P hP le_rfl
    _ ≤ capLsc Ps F := le_iSup₂_of_le u huF le_rfl

private lemma approx_off_open (hprob : ∀ P ∈ Ps, IsProbabilityMeasure P)
    {f : Ω T → ℝ} (hf : InL Ps f) {d : ℝ} (hd : 0 < d) {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ (u : Ω T →ᵇ ℝ) (U : Set (Ω T)), IsOpen U ∧ (∀ P ∈ Ps, P U ≤ b) ∧
      ∀ x ∉ U, |u x - f x| ≤ d := by
  obtain ⟨φ, hφ⟩ := hf
  have hpos : 0 < ENNReal.ofReal d * b ^ (1 / 2 : ℝ) :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hd, ENNReal.rpow_pos_of_nonneg hb (by norm_num)⟩
  obtain ⟨n, hn⟩ := (hφ.eventually (gt_mem_nhds hpos)).exists
  change cap Ps (fun x => φ n x - f x) < ENNReal.ofReal d * b ^ (1 / 2 : ℝ) at hn
  unfold cap at hn
  obtain ⟨F, hF⟩ := iInf_lt_iff.mp hn
  obtain ⟨ho, hF⟩ := iInf_lt_iff.mp hF
  obtain ⟨hmaj, hsmall⟩ := iInf_lt_iff.mp hF
  refine ⟨φ n, {x | ENNReal.ofReal d < F x}, ho.isOpen_preimage _, ?_, ?_⟩
  · intro P hP
    have := hprob P hP
    exact superlevel_bound ho hd hsmall hP
  · intro x hx
    rw [← ENNReal.ofReal_le_ofReal_iff hd.le, ← Real.enorm_eq_ofReal_abs]
    exact (hmaj x).trans (le_of_not_gt hx)

private lemma cover_gap (hprob : ∀ P ∈ Ps, IsProbabilityMeasure P)
    {f g : Ω T → ℝ} (hf : InL Ps f) (hg : InL Ps g) (hfg : ∀ P ∈ Ps, f ≤ᵐ[P] g)
    {r : ℝ} (hr : 0 < r) {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ W : Set (Ω T), IsOpen W ∧ (∀ P ∈ Ps, P W ≤ b) ∧ ∀ x ∉ W, f x - g x ≤ r := by
  have hd : 0 < r / 4 := by positivity
  have hb' : 0 < b / 2 := ENNReal.div_pos hb.ne' (by norm_num)
  obtain ⟨u, U, hU, hUP, hu⟩ := approx_off_open hprob hf hd hb'
  obtain ⟨v, V, hV, hVP, hv⟩ := approx_off_open hprob hg hd hb'
  let D := {x | r / 2 < u x - v x}
  have hD : IsOpen D := isOpen_lt continuous_const (u.continuous.sub v.continuous)
  refine ⟨(U ∪ V) ∪ D, (hU.union hV).union hD, ?_, ?_⟩
  · intro P hP
    have hsub : ∀ᵐ x ∂P, x ∈ (U ∪ V) ∪ D → x ∈ U ∪ V := by
      filter_upwards [hfg P hP] with x hx
      intro hw
      by_contra hout
      have hdx : r / 2 < u x - v x := Or.resolve_left hw hout
      have hux := (abs_le.mp (hu x (fun h => hout (Or.inl h)))).2
      have hvx := (abs_le.mp (hv x (fun h => hout (Or.inr h)))).1
      linarith
    exact (measure_mono_ae hsub).trans <| (measure_union_le U V).trans <|
      (add_le_add (hUP P hP) (hVP P hP)).trans (ENNReal.add_halves b).le
  · intro x hx
    have hdx : u x - v x ≤ r / 2 := le_of_not_gt fun h => hx (Or.inr h)
    have hux := (abs_le.mp (hu x (fun h => hx (Or.inl (Or.inl h))))).1
    have hvx := (abs_le.mp (hv x (fun h => hx (Or.inl (Or.inr h))))).2
    linarith

private lemma cap_open_bound {A W : Set (Ω T)} (hAW : A ⊆ W) (hW : IsOpen W)
    {ε : ℝ≥0∞} (hP : ∀ P ∈ Ps, P W ≤ ε ^ 2) : cap Ps (A.indicator 1) ≤ ε := by
  have ho := hW.lowerSemicontinuous_indicator (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)
  have hmaj : ∀ x, ‖A.indicator (1 : Ω T → ℝ) x‖ₑ ≤ W.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ A
    · simp [hx, hAW hx]
    · simp [hx]
  refine iInf_le_of_le _ (iInf_le_of_le ho (iInf_le_of_le hmaj ?_))
  refine iSup₂_le fun φ hφ => iSup₂_le fun P hp => ?_
  calc
    eLpNorm (φ : Ω T → ℝ) 2 P ≤ eLpNorm (W.indicator fun _ => (1 : ℝ)) 2 P := by
      apply eLpNorm_mono_enorm
      intro x
      rw [Real.enorm_of_nonneg (hφ x).1]
      refine (hφ x).2.trans ?_
      by_cases hx : x ∈ W <;> simp [hx]
    _ = P W ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_indicator_const hW.measurableSet (by norm_num) (by norm_num)]
      norm_num
    _ ≤ (ε ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (hP P hp) (by norm_num)
    _ = ε := by simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) ε

end

theorem solution (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (f g : Ω T → ℝ) (hf : InL Ps f) (hg : InL Ps g) (hfg : ∀ P ∈ Ps, f ≤ᵐ[P] g) :
    QS Ps (fun ω => f ω ≤ g ω) := by
  have hprob : ∀ P ∈ Ps, IsProbabilityMeasure P := fun P hP => (hPs P hP).1.1
  let A := {x | g x < f x}
  refine ⟨A, ?_, fun x hx => le_of_not_gt hx⟩
  unfold IsPolar
  by_contra hne
  obtain ⟨ε, hε, hlt⟩ := exists_between (pos_iff_ne_zero.mpr hne)
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (pow_ne_zero 2 hε.ne') ℕ
  choose W hW hPW hout using fun n : ℕ =>
    cover_gap hprob hf hg hfg (show 0 < 1 / (n + 1 : ℝ) by positivity) (hb n)
  apply hlt.not_ge
  refine cap_open_bound (W := ⋃ n, W n) ?_ (isOpen_iUnion hW) ?_
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show g x < f x from hx))
    exact Set.mem_iUnion.mpr ⟨n, by_contra fun h => hn.not_ge (hout n x h)⟩
  · intro P hP
    exact (measure_iUnion_le W).trans <|
      (ENNReal.tsum_le_tsum fun n => hPW n P hP).trans hsum.le
