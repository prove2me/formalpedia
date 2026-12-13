-- Prove2me | solution 1 for CatalyticLorenzRE.eq_B17
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:34:47.701574+00:00
-- url     : https://prove2.me/submissions/b1320ce0-4e46-456d-a436-af4c5d7682b3

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder
namespace CatalyticLorenzRE

lemma eqB17_bounds (h : ℝ → ℝ) (hh : IsAdmissible h) :
    (∀ γ : ℝ, 0 ≤ γ → 1 - γ ≤ h γ ∧ h γ ≤ 1 ∧ 0 ≤ h γ) := by
  obtain ⟨hr, _, _, hlip, h0, _⟩ := hh
  intro γ hγ
  have h1 := hlip.dist_le_mul (0 : ℝ) (Set.mem_Ici.2 le_rfl) γ hγ
  rw [Real.dist_eq, Real.dist_eq, h0] at h1
  have := abs_le.1 h1
  simp at this
  rw [abs_of_nonneg hγ] at this
  refine ⟨by linarith [this.2], (hr γ hγ).2, (hr γ hγ).1⟩

lemma eqB17_R (h : ℝ → ℝ) (R : ℝ) (hh : IsAdmissible h) (hR : VanishesFrom h R) : 1 ≤ R := by
  obtain ⟨hr, _, _, hlip, h0, _⟩ := hh
  by_contra hlt
  push Not at hlt
  by_cases hR0 : R ≤ 0
  · have := hR 0 hR0
    rw [h0] at this; norm_num at this
  · push Not at hR0
    have h1 := hlip.dist_le_mul (0 : ℝ) (Set.mem_Ici.2 le_rfl) R (Set.mem_Ici.2 hR0.le)
    rw [Real.dist_eq, Real.dist_eq, h0, hR R le_rfl] at h1
    simp at h1
    rw [abs_of_pos hR0] at h1
    linarith

theorem eqB17_main (h k : ℝ → ℝ) (R : ℝ) (hh : IsAdmissible h) (hk : IsAdmissible k)
    (hhR : VanishesFrom h R) (hkR : VanishesFrom k R)
    (hδ0 : 0 < supNorm (fun γ => h γ - k γ)) (hδ1 : supNorm (fun γ => h γ - k γ) ≤ 1) :
    IntegrableOn (fun γ => (h γ - k γ) / γ) (Set.Ioi 0) ∧
    1 / Real.log 2 * |∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ| ≤
      supNorm (fun γ => h γ - k γ) / Real.log 2 *
        (1 + Real.log (R / supNorm (fun γ => h γ - k γ))) := by
  set δ := supNorm (fun γ => h γ - k γ) with hδ
  have hR1 := eqB17_R h R hh hhR
  have hbh := eqB17_bounds h hh
  have hbk := eqB17_bounds k hk
  -- |g| ≤ δ
  have hbdd : BddAbove (Set.range fun γ : Set.Ici (0 : ℝ) => |h γ - k γ|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨γ, hγ⟩, rfl⟩
    have a := hbh γ hγ
    have b := hbk γ hγ
    rw [abs_le]; constructor <;> linarith [a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2]
  have hgδ : ∀ γ : ℝ, 0 ≤ γ → |h γ - k γ| ≤ δ := fun γ hγ =>
    le_ciSup hbdd (⟨γ, hγ⟩ : Set.Ici (0 : ℝ))
  have hgγ : ∀ γ : ℝ, 0 ≤ γ → |h γ - k γ| ≤ γ := by
    intro γ hγ
    have a := hbh γ hγ
    have b := hbk γ hγ
    rw [abs_le]; constructor <;> linarith [a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2]
  have hgR : ∀ γ : ℝ, R ≤ γ → h γ - k γ = 0 := fun γ hγ => by
    rw [hhR γ hγ, hkR γ hγ]; simp
  have hδR : δ ≤ R := le_trans hδ1 hR1
  -- measurability
  have hcont : ContinuousOn (fun γ => (h γ - k γ) / γ) (Set.Ioi 0) := by
    have c1 : ContinuousOn h (Set.Ioi 0) :=
      (hh.2.2.2.1.continuousOn).mono Set.Ioi_subset_Ici_self
    have c2 : ContinuousOn k (Set.Ioi 0) :=
      (hk.2.2.2.1.continuousOn).mono Set.Ioi_subset_Ici_self
    exact (c1.sub c2).div continuousOn_id (fun x hx => ne_of_gt hx)
  have hmeas : AEStronglyMeasurable (fun γ => (h γ - k γ) / γ) (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  -- dominating function
  set B : ℝ → ℝ := fun γ => (Set.Ioc 0 δ).indicator (fun _ => (1 : ℝ)) γ
      + (Set.Ioc δ R).indicator (fun γ => δ / γ) γ with hB
  have hB1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 δ) := by
    simp
  have hB2 : IntegrableOn (fun γ : ℝ => δ / γ) (Set.Ioc δ R) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hδR]
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le hδR] at hx
    exact ne_of_gt (lt_of_lt_of_le hδ0 hx.1)
  have hBint : Integrable B (volume.restrict (Set.Ioi 0)) := by
    have i1 : Integrable ((Set.Ioc 0 δ).indicator (fun _ => (1 : ℝ))) (volume.restrict (Set.Ioi 0)) :=
      (integrable_indicator_iff measurableSet_Ioc).2 (hB1.mono_measure Measure.restrict_le_self)
    have i2 : Integrable ((Set.Ioc δ R).indicator (fun γ => δ / γ)) (volume.restrict (Set.Ioi 0)) :=
      (integrable_indicator_iff measurableSet_Ioc).2 (hB2.mono_measure Measure.restrict_le_self)
    exact i1.add i2
  have hdom : ∀ γ ∈ Set.Ioi (0 : ℝ), ‖(h γ - k γ) / γ‖ ≤ B γ := by
    intro γ hγ
    have hγ0 : (0 : ℝ) < γ := hγ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hγ0]
    have hB1' : 0 ≤ (Set.Ioc δ R).indicator (fun γ => δ / γ) γ :=
      Set.indicator_nonneg (fun x hx => div_nonneg hδ0.le (by linarith [hx.1, hδ0])) γ
    have hB2' : 0 ≤ (Set.Ioc 0 δ).indicator (fun _ => (1 : ℝ)) γ :=
      Set.indicator_nonneg (fun x hx => zero_le_one) γ
    by_cases c1 : γ ≤ δ
    · have : (Set.Ioc 0 δ).indicator (fun _ => (1 : ℝ)) γ = 1 := by
        rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hγ0, c1⟩)]
      rw [hB]; simp only
      rw [div_le_iff₀ hγ0]
      nlinarith [hgγ γ hγ0.le]
    · push Not at c1
      by_cases c2 : γ ≤ R
      · have : (Set.Ioc δ R).indicator (fun γ => δ / γ) γ = δ / γ := by
          rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨c1, c2⟩)]
        rw [hB]; simp only
        rw [this]
        have : |h γ - k γ| / γ ≤ δ / γ := div_le_div_of_nonneg_right (hgδ γ hγ0.le) hγ0.le
        linarith
      · push Not at c2
        rw [hgR γ c2.le]; simp only [abs_zero, zero_div]
        rw [hB]; simp only; linarith
  have hint : IntegrableOn (fun γ => (h γ - k γ) / γ) (Set.Ioi 0) :=
    Integrable.mono' hBint hmeas ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hdom))
  refine ⟨hint, ?_⟩
  -- integral of B
  have hBval : ∫ γ in Set.Ioi (0 : ℝ), B γ = δ + δ * Real.log (R / δ) := by
    rw [hB]
    simp only
    rw [integral_add (by exact (integrable_indicator_iff measurableSet_Ioc).2 (hB1.mono_measure Measure.restrict_le_self))
      (by exact (integrable_indicator_iff measurableSet_Ioc).2 (hB2.mono_measure Measure.restrict_le_self))]
    rw [setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc]
    have e1 : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 δ = Set.Ioc 0 δ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; tauto
    have e2 : Set.Ioi (0 : ℝ) ∩ Set.Ioc δ R = Set.Ioc δ R := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨lt_trans hδ0 h.1, h⟩
    rw [e1, e2]
    have i1 : ∫ x in Set.Ioc 0 δ, (1 : ℝ) = δ := by
      simp [hδ0.le]
    have i2 : ∫ x in Set.Ioc δ R, δ / x = δ * Real.log (R / δ) := by
      rw [← intervalIntegral.integral_of_le hδR]
      have : (fun x : ℝ => δ / x) = fun x => δ * x⁻¹ := by
        funext x; rw [div_eq_mul_inv]
      rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos hδ0 (lt_of_lt_of_le hδ0 hδR)]
    rw [i1, i2]
  have hnorm : |∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ| ≤ δ + δ * Real.log (R / δ) := by
    calc |∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ|
        = ‖∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ γ in Set.Ioi (0 : ℝ), ‖(h γ - k γ) / γ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ γ in Set.Ioi (0 : ℝ), B γ :=
          setIntegral_mono_on hint.norm hBint measurableSet_Ioi hdom
      _ = _ := hBval
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc 1 / Real.log 2 * |∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ|
      ≤ 1 / Real.log 2 * (δ + δ * Real.log (R / δ)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = δ / Real.log 2 * (1 + Real.log (R / δ)) := by field_simp

end CatalyticLorenzRE

theorem solution (h k : ℝ → ℝ) (R : ℝ) (hh : CatalyticLorenzRE.IsAdmissible h)
    (hk : CatalyticLorenzRE.IsAdmissible k)
    (hhR : CatalyticLorenzRE.VanishesFrom h R) (hkR : CatalyticLorenzRE.VanishesFrom k R)
    (hδ0 : 0 < CatalyticLorenzRE.supNorm (fun γ => h γ - k γ))
    (hδ1 : CatalyticLorenzRE.supNorm (fun γ => h γ - k γ) ≤ 1) :
    MeasureTheory.IntegrableOn (fun γ => (h γ - k γ) / γ) (Set.Ioi 0) ∧
    1 / Real.log 2 * |∫ γ in Set.Ioi (0 : ℝ), (h γ - k γ) / γ| ≤
      CatalyticLorenzRE.supNorm (fun γ => h γ - k γ) / Real.log 2 *
        (1 + Real.log (R / CatalyticLorenzRE.supNorm (fun γ => h γ - k γ))) :=
  CatalyticLorenzRE.eqB17_main h k R hh hk hhR hkR hδ0 hδ1
