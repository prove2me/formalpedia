-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvActualZeroReturnAfterRuinGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:08:38.89986+00:00
-- url     : https://prove2.me/submissions/05c1cd5c-f2d5-41e3-aff0-c42da343e45a

import Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
import Theorems.hex_18.hex_d2.Thm_Kyprianou_Ch08_StageB_fixedReserveAndShiftedInfimumDepthProduct
import Theorems.hex_e6.hex_77.Thm_Kyprianou_Ch08_StageB_positiveDiagonalNullOfIndependentContinuousCDF
import Theorems.hex_33.hex_2c.Thm_Kyprianou_Ch08_StageB_noZeroBeforeStrictRuinOfShiftedInfimumNull
import Theorems.hex_07.hex_38.Thm_Kyprianou_Ch08_StageB_firstZeroReturnAsStrictPostRuinUpcrossing
import Theorems.hex_bd.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReserveUniqueStoppedRuinJump
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- The actual zero-return event in a positive-drift BV model occurs
    exactly when there is a finite initial strict ruin followed by
    a strict return to the positive half-line. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2))
    (hLeftM : Measurable (fun p : ℝ≥0 × Ω =>
      Function.leftLim (fun u => X.X u p.2) p.1)) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf
      {u | ∃ t : ℝ≥0, u = (t : WithTop ℝ≥0) ∧ 0 < t ∧ X.X t w < 0}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    (∀ᵐ w ∂P, τ w ≠ ⊤ → X.X (r w) w < 0) ∧
      (∀ᵐ w ∂P, (∃ t : ℝ≥0, 0 < t ∧ X.X t w = 0) ↔
        (τ w ≠ ⊤ ∧ ∃ u : ℝ≥0, 0 < u ∧ 0 < X.X (r w + u) w)) := by
  classical
  intro τ r
  let μ : Measure ℝ := expMeasure 1
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have hμ (a b : ℝ) (ha : 0 < a) (hab : a < b) : 0 < μ (Ioo a b) := by
    let d := (a+b)/2
    have had : a < d := by dsimp [d]; linarith
    have hdb : d < b := by dsimp [d]; linarith
    have hd0 : 0 ≤ d := ha.le.trans had.le
    have hs : Ioc a d ⊆ Ioo a b := fun _ hx => ⟨hx.1, hx.2.trans_lt hdb⟩
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [← measure_cdf μ, StieltjesFunction.measure_Ioc,
      cdf_expMeasure_eq (show (0 : ℝ) < 1 from zero_lt_one),
      cdf_expMeasure_eq (show (0 : ℝ) < 1 from zero_lt_one),
      if_pos hd0, if_pos ha.le, ENNReal.ofReal_pos]
    have he : Real.exp (-(1*d)) < Real.exp (-(1*a)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  let δ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0)+1)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    simp only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_zero]; exact tendsto_one_div_add_atTop_nhds_zero_nat)
  have hDep := Kyprianou.Ch04.exercise41PositiveDepartureV7 P F X hBV hd
  have hInitial : ∀ᵐ w ∂P, ∃ e : ℝ≥0, 0 < e ∧
      ∀ t : ℝ≥0, 0 < t → t < e → 0 < X.X t w := by
    filter_upwards [hDep] with w hw
    simpa only [zero_add] using hw 0 (X.X_zero w)
  let B : ℕ → Set (Ω × ℝ) := fun n =>
      {p | 0 < X.X (δ n) p.1 ∧
        sInf {y : ℝ | ∃ u : ℝ≥0, u ≤ p.2.toNNReal ∧
          y = X.X (δ n + u) p.1 - X.X (δ n) p.1} = -X.X (δ n) p.1}
  have hPosDiag (n : ℕ) : MeasurableSet (B n) ∧ (P.prod μ) (B n) = 0 := by
    let A : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X t p.1}
    let C : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X (δ n+t) p.1 - X.X (δ n) p.1}
    obtain ⟨hmA, hmC, hLaw⟩ := fixedReserveAndShiftedInfimumDepthProduct X (δ n) μ
    have hU : Measurable fun p : Ω × ℝ => X.X (δ n) p.1 :=
      ((X.adapted (δ n)).mono (F.le _) le_rfl).comp measurable_fst
    have hU' : Measurable fun p : Ω × ℝ => (X.X (δ n) p.1,C p) :=
      hU.prodMk hmC
    have hB : B n = {p | 0 < X.X (δ n) p.1 ∧ X.X (δ n) p.1 = C p} := by
      ext p
      simp only [B, C, mem_setOf_eq]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁, by linarith⟩
    rw [hB]
    refine ⟨(measurableSet_lt measurable_const hU).inter (measurableSet_eq_fun hU hmC), ?_⟩
    haveI : IsProbabilityMeasure ((P.prod μ).map A) :=
      Measure.isProbabilityMeasure_map hmA.aemeasurable
    exact positiveDiagonalNullOfIndependentContinuousCDF (P.prod μ)
      (fun p : Ω × ℝ => (X.X (δ n) p.1,C p)) hU'
      (P.map (X.X (δ n))) ((P.prod μ).map A) hLaw
      (exponentialInfimumDepthCDFContinuousPositive P X D hEq 1 zero_lt_one)
  have hBefore := noZeroBeforeStrictRuinOfShiftedInfimumNull
    P μ hμ X.X δ hδpos hδ hInitial (fun n => (hPosDiag n).1) (fun n => (hPosDiag n).2)
  let L : ℝ≥0 → Ω → ℝ := fun t w => Function.leftLim (fun u => X.X u w) t
  have hLeft (w : Ω) (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun s => X.X s w) (𝓝[<] t) (𝓝 (L t w)) :=
    tendsto_leftLim_of_tendsto (X.leftLim w t ht)
  have hNeg : ∀ᵐ w ∂P, τ w ≠ ⊤ → X.X (r w) w < 0 := by
    filter_upwards [hDep] with w hw hfin
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have ht' : τ w = (t : WithTop ℝ≥0) := ht.symm
    have htw : r w = t := by
      change (τ w).untopD 0 = t
      rw [ht', WithTop.untopD_coe]
    have hj := (bvZeroReserveUniqueStoppedRuinJump (fun s => X.X s w) (fun s => L s w)
      (hJoint.comp (measurable_id.prodMk measurable_const))
      (hLeftM.comp (measurable_id.prodMk measurable_const))
      (X.X_zero w) (X.rightCont w) (hLeft w) hw 0 0 0).1
    rw [htw]
    exact (hj t (by simpa only [τ, and_comm, and_left_comm, and_assoc, eq_comm] using ht')).2.1
  refine ⟨hNeg, ?_⟩
  filter_upwards [hNeg, hDep, hBefore] with w hwN hwD hwB
  by_cases hfin : τ w = ⊤
  · simp only [hfin, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨t,ht,hzero⟩
    have hx := hwB t ht hzero
    exact (not_le.mpr (WithTop.coe_lt_top t)) (show (⊤ : WithTop ℝ≥0) ≤ t by
      simpa only [← hfin, τ, and_comm, and_left_comm, and_assoc, eq_comm] using hx)
  · have hτr : τ w = (r w : WithTop ℝ≥0) := by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
      change τ w = ((τ w).untopD 0 : ℝ≥0)
      rw [← ht, WithTop.untopD_coe]
    have hPrior (t : ℝ≥0) (ht : 0 < t) (hzero : X.X t w = 0) : r w ≤ t := by
      apply WithTop.coe_le_coe.mp
      rw [← hτr]
      simpa only [τ, and_comm, and_left_comm, and_assoc, eq_comm] using hwB t ht hzero
    have hGeometry := firstZeroReturnAsStrictPostRuinUpcrossing
      (fun t => X.X t w) (fun t => L t w) (r w) (hwN hfin)
      (X.rightCont w) (hLeft w) (fun t ht => X.noPosJumps w t _ ht (hLeft w t ht))
      hwD hPrior
    have hfinite (A : Set (WithTop ℝ≥0)) (hA : ⊤ ∉ A) : sInf A ≠ ⊤ ↔ A.Nonempty := by
      constructor
      · intro hn
        by_contra! he
        rw [he,sInf_empty] at hn
        exact hn rfl
      · rintro ⟨a, ha⟩ h
        exact hA (eq_top_iff.mpr (h ▸ sInf_le ha) ▸ ha)
    have hz := hfinite {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X.X u w = 0} (by
        rintro ⟨u,_,hu,_⟩
        exact WithTop.coe_ne_top hu)
    have hp := hfinite {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      r w < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < X.X u w} (by
        rintro ⟨u,_,hu,_⟩
        exact WithTop.coe_ne_top hu)
    rw [hGeometry] at hz
    simp only [hfin, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨t,ht,ht0⟩
      obtain ⟨_,u,hu,rfl,hu0⟩ := hp.mp (hz.mpr ⟨t,t,ht,rfl,ht0⟩)
      exact ⟨u-r w, tsub_pos_iff_lt.mpr hu, by
        simpa only [add_tsub_cancel_of_le hu.le] using hu0⟩
    · rintro ⟨u, hu, hu0⟩
      have hr : r w < r w + u := lt_add_of_pos_right _ hu
      obtain ⟨_,t,ht,rfl,ht0⟩ := hz.mp (hp.mpr ⟨r w+u,r w+u,hr,rfl,hu0⟩)
      exact ⟨t,ht,ht0⟩
