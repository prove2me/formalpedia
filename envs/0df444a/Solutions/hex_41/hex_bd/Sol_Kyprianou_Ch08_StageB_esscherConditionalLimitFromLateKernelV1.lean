-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.esscherConditionalLimitFromLateKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:49:00.043393+00:00
-- url     : https://prove2.me/submissions/cdca6ff3-0e73-49f4-bc18-a5e0ea599d5e

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_d6.hex_89.Thm_Kyprianou_Ch08_StageB_p2m81_conditional_passage_limit_of_early_bound
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem measurable_discounted (q : ℝ) :
    Measurable (discountedAt q : WithTop ℝ≥0 → ℝ) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0))).exp
  have hEq : discountedAt q = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

private theorem discounted_one_bounds (z : WithTop ℝ≥0) :
    0 ≤ discountedAt 1 z ∧ discountedAt 1 z ≤ 1 := by
  cases z with
  | top => simp [discountedAt]
  | coe u =>
    change 0 ≤ Real.exp (-(1 : ℝ) * (u : ℝ)) ∧ Real.exp (-(1 : ℝ) * (u : ℝ)) ≤ 1
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (t : ℝ≥0) (A : Set Ω) (hA : NullMeasurableSet A P)
    (L : ℝ → Set Ω) (hL : Monotone L)
    (hLm : ∀ a, NullMeasurableSet (L a) P) (hcover : (⋃ a, L a) = univ)
    (hτ : ∀ a : ℝ, 0 ≤ a → AEMeasurable (tauPlus D.X a) P)
    (hEarly : ∀ a : ℝ, 0 ≤ a → ∀ᵐ ω ∂P,
      ω ∉ L a → tauPlus D.X a ω ≤ (t : WithTop ℝ≥0))
    (hLate : ∀ a : ℝ, 0 ≤ a →
      P ((A ∩ L a) ∩ {ω | tauPlus D.X a ω ≠ ⊤}) =
        ∫⁻ ω in A ∩ L a, ENNReal.ofReal (Real.exp (-(Phi ψ 0 * (a - D.X t ω)))) ∂P) :
    Tendsto (fun a : ℝ =>
      (P (A ∩ {ω | tauPlus D.X a ω ≠ ⊤})).toReal /
        (P {ω | tauPlus D.X a ω ≠ ⊤}).toReal)
      atTop (𝓝 ((esscherFiniteTimeLaw
        (SpectrallyNegativeModel.toData P D) ψ (Phi ψ 0) t) A).toReal) := by
  classical
  obtain ⟨hRoots, hLap⟩ := Kyprianou.Ch08.StageB.sourceUpperPassageTransformV1 Ω P D ψ hψ
  have hPhi0 := (hRoots 0 le_rfl).1.2.1
  have hPhi1 := (hRoots 1 zero_le_one).1.2.1
  have hRootVal1 : ψ (Phi ψ 1) = 1 := hPhi1.2
  have hgap : Phi ψ 0 < Phi ψ 1 :=
    ((hRoots 0 le_rfl).2 _ hPhi1.1).2 (by rw [hRootVal1]; exact zero_lt_one)
  let T : ℝ → Set Ω := fun a => {ω | tauPlus D.X a ω ≠ ⊤}
  let E : ℝ → Set Ω := fun a => (A ∩ T a) ∩ (L a)ᶜ
  let w : Ω → ℝ := fun ω => Real.exp (Phi ψ 0 * D.X t ω)
  have hw : Integrable w P := by
    by_cases ht : t = 0
    · subst t
      simp [w, D.levy.start_zero]
    · exact (hψ _ t hPhi0.1 (lt_of_le_of_ne (zero_le : 0 ≤ t) (Ne.symm ht))).1
  have hTarget : ((esscherFiniteTimeLaw
      (SpectrallyNegativeModel.toData P D) ψ (Phi ψ 0) t) A).toReal =
        ∫ ω in A, w ω ∂P := by
    unfold esscherFiniteTimeLaw
    change (P.withDensity (fun ω => ENNReal.ofReal (esscherDensity
      (SpectrallyNegativeModel.toData P D) ψ (Phi ψ 0) t ω)) A).toReal = _
    rw [withDensity_apply₀ _ hA]
    have hEq (ω : Ω) : esscherDensity (SpectrallyNegativeModel.toData P D) ψ
        (Phi ψ 0) t ω = w ω := by
      simp [esscherDensity, SpectrallyNegativeModel.toData, hPhi0.2, w]
    simp_rw [hEq]
    rw [← ofReal_integral_eq_lintegral_ofReal hw.integrableOn (Eventually.of_forall fun _ =>
      (Real.exp_pos _).le), ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  have hmT (a : ℝ) (ha : 0 ≤ a) : NullMeasurableSet (T a) P := by
    change NullMeasurableSet ((tauPlus D.X a) ⁻¹' {⊤}ᶜ) P
    exact (hτ a ha).nullMeasurable (measurableSet_singleton ⊤).compl
  have hDen (a : ℝ) (ha : 0 ≤ a) : (P (T a)).toReal = Real.exp (-(Phi ψ 0 * a)) := by
    calc
      _ = ∫ ω, (T a).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator₀ (hmT a ha), integral_const]
        simp [measureReal_def]
      _ = ∫ ω, discountedAt 0 (tauPlus D.X a ω) ∂P := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro ω
        rw [Set.indicator_apply]
        change (if tauPlus D.X a ω ≠ ⊤ then (1 : ℝ) else 0) =
          discountedAt 0 (tauPlus D.X a ω)
        generalize tauPlus D.X a ω = z
        cases z with
        | top => simp [discountedAt]
        | coe u =>
          rw [if_pos (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]
          simp [discountedAt]
      _ = _ := by simpa only [neg_mul] using hLap 0 le_rfl a ha
  have hBound (a : ℝ) (ha : 0 ≤ a) :
      (P (E a)).toReal ≤ Real.exp ((t : ℝ) - Phi ψ 1 * a) := by
    let f : Ω → ℝ := fun ω => discountedAt 1 (tauPlus D.X a ω)
    have hf : Integrable f P := (integrable_const (1 : ℝ)).mono'
      ((measurable_discounted 1).comp_aemeasurable (hτ a ha)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        have hb := discounted_one_bounds (tauPlus D.X a ω)
        simpa only [f, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2)
    have he : NullMeasurableSet (E a) P := (hA.inter (hmT a ha)).inter (hLm a).compl
    have hC : (fun _ : Ω => Real.exp (-(t : ℝ))) ≤ᵐ[P.restrict (E a)] f := by
      apply (ae_restrict_iff'₀ he).2
      filter_upwards [hEarly a ha] with ω hω heω
      have hb := hω heω.2
      change Real.exp (-(t : ℝ)) ≤ discountedAt 1 (tauPlus D.X a ω)
      generalize tauPlus D.X a ω = z at hb ⊢
      cases z with
      | top => exact (not_le_of_gt (WithTop.coe_lt_top t) hb).elim
      | coe u =>
        have hut : u ≤ t := WithTop.coe_le_coe.mp hb
        have hu : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast hut
        simpa [discountedAt] using Real.exp_le_exp.mpr (neg_le_neg hu)
    have hh : (P (E a)).toReal * Real.exp (-(t : ℝ)) ≤ Real.exp (-(Phi ψ 1 * a)) := by
      calc
        _ = ∫ ω in E a, Real.exp (-(t : ℝ)) ∂P := by rw [integral_const, measureReal_restrict_apply_univ]; rfl
        _ ≤ ∫ ω in E a, f ω ∂P := integral_mono_ae (integrable_const _) hf.integrableOn hC
        _ ≤ ∫ ω, f ω ∂P :=
          setIntegral_le_integral hf (Eventually.of_forall fun ω => (discounted_one_bounds _).1)
        _ = _ := by simpa only [neg_mul] using hLap 1 zero_le_one a ha
    calc
      _ ≤ Real.exp (-(Phi ψ 1 * a)) / Real.exp (-(t : ℝ)) :=
        (le_div_iff₀ (Real.exp_pos _)).2 hh
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  have hSplit (a : ℝ) (ha : 0 ≤ a) :
      (P (A ∩ T a)).toReal = (P (E a)).toReal +
        Real.exp (-(Phi ψ 0 * a)) * (∫ ω in A ∩ L a, w ω ∂P) := by
    have hU : A ∩ T a = E a ∪ ((A ∩ L a) ∩ T a) := by
      ext ω
      by_cases h : ω ∈ L a <;> simp [E, h, and_comm]
    have hD : Disjoint (E a) ((A ∩ L a) ∩ T a) := by
      rw [Set.disjoint_left]
      exact fun ω he hl => he.2 hl.1.2
    rw [hU, measure_union₀ ((hA.inter (hLm a)).inter (hmT a ha)) hD.aedisjoint,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hLate a ha]
    congr 1
    have hF (ω : Ω) : Real.exp (-(Phi ψ 0 * (a - D.X t ω))) =
        Real.exp (-(Phi ψ 0 * a)) * w ω := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hF]
    have hfi : IntegrableOn (fun ω => Real.exp (-(Phi ψ 0 * a)) * w ω) (A ∩ L a) P :=
      (hw.const_mul _).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ =>
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), integral_const_mul]
  rw [hTarget]
  exact Kyprianou.Ch08.StageB.p2m81_conditional_passage_limit_of_early_bound P A hA L hL hLm hcover w hw
    (fun a => (P (A ∩ T a)).toReal) (fun a => (P (T a)).toReal) (fun a => (P (E a)).toReal)
    (Phi ψ 0) (Phi ψ 1) t hgap ((eventually_ge_atTop 0).mono hDen)
    ((eventually_ge_atTop 0).mono hSplit)
    ((eventually_ge_atTop 0).mono fun a ha => ⟨ENNReal.toReal_nonneg, hBound a ha⟩)
