-- Prove2me | Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
-- name    : DeGiorgi_SobolevSpace_Approximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:42:52.657078+00:00
-- url     : https://prove2.me/theorems/be8a5a22-1f83-585b-8e73-fe6c28de852f
-- title:
--   Approximation
-- statement:
--   Definitions and structural lemmas for Approximation, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff
import Theorems.hex_d2.hex_21.Thm_DeGiorgi_HasWeakPartialDeriv_of_eLpNormApprox_p
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem zero_outside_of_tsupport_subset
    {Ω : Set E} {f : E → ℝ}
    (hsub : tsupport f ⊆ Ω) {x : E} (hx : x ∉ Ω) :
    f x = 0 := by
  by_cases hfx : f x = 0
  · exact hfx
  · exfalso
    exact hx (hsub (subset_tsupport f (mem_support.mpr hfx)))
theorem fderiv_apply_zero_outside_of_tsupport_subset
    {Ω : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsub : tsupport f ⊆ Ω) {x : E} (hx : x ∉ Ω) (i : Fin d) :
    (fderiv ℝ f x) (EuclideanSpace.single i 1) = 0 := by
  let _ := (inferInstance : NeZero d)
  let _ := hf
  apply zero_outside_of_tsupport_subset
    (Ω := Ω)
    (f := fun y => (fderiv ℝ f y) (EuclideanSpace.single i 1))
  · exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans hsub
  · exact hx
noncomputable def zeroExtend_memW1pWitness_p
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω)
    (hw : MemW1pWitness (ENNReal.ofReal p) v Ω) :
    MemW1pWitness (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  let hw₀ : MemW1pWitness (ENNReal.ofReal p) v Ω := Classical.choose hv.2
  let hExφ := Classical.choose_spec hv.2
  let φ : ℕ → E → ℝ := Classical.choose hExφ
  have hφspec := Classical.choose_spec hExφ
  have hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := hφspec.1
  have hφ_compact : ∀ n, HasCompactSupport (φ n) := hφspec.2.1
  have hφ_sub : ∀ n, tsupport (φ n) ⊆ Ω := hφspec.2.2.1
  have hφ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) := hφspec.2.2.2.1
  have hφ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0) := hφspec.2.2.2.2
  let G : E → E := fun x =>
    WithLp.toLp 2 fun i => Ω.indicator (fun y => hw.weakGrad y i) x
  refine
    { memLp := ?_
      weakGrad := G
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · simpa using
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := Ω) (f := v) (p := ENNReal.ofReal p) hΩ_meas).2 hw.memLp
  · intro i
    simpa [G, PiLp.toLp_apply] using
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := Ω) (f := fun y => hw.weakGrad y i) (p := ENNReal.ofReal p) hΩ_meas).2
        (hw.weakGrad_component_memLp i)
  · intro i
    have hp_le : 1 ≤ p := le_of_lt hp
    have hcompΩ :
        (fun x => hw₀.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hw.weakGrad x i) := by
      exact HasWeakPartialDeriv.ae_eq hΩ (hw₀.isWeakGrad i) (hw.isWeakGrad i)
        ((hw₀.weakGrad_component_memLp i).locallyIntegrable (by
          simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
        ((hw.weakGrad_component_memLp i).locallyIntegrable (by
          simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
    refine HasWeakPartialDeriv.of_eLpNormApprox_p
      (d := d) (Ω := Set.univ) (p := p) (hΩ := isOpen_univ) (hp := hp)
      (i := i) (f := Ω.indicator v) (g := fun x => G x i)
      (ψ := φ)
      (gψ := fun n x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Measure.restrict_univ]
      simpa using
        (MeasureTheory.memLp_indicator_iff_restrict
          (μ := volume) (s := Ω) (f := v) (p := ENNReal.ofReal p) hΩ_meas).2 hw.memLp
    · rw [Measure.restrict_univ]
      simpa [G, PiLp.toLp_apply] using
        (MeasureTheory.memLp_indicator_iff_restrict
          (μ := volume) (s := Ω) (f := fun y => hw.weakGrad y i) (p := ENNReal.ofReal p) hΩ_meas).2
          (hw.weakGrad_component_memLp i)
    · intro n
      simpa using
        HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i) (f := φ n)
          isOpen_univ ((hφ_smooth n).of_le (by norm_cast))
    · intro n
      have hφ_memLp :
          MemLp (φ n) (ENNReal.ofReal p) (volume.restrict Ω) :=
        ((hφ_smooth n).continuous.memLp_of_hasCompactSupport (hφ_compact n)).restrict Ω
      have hEq :
          (fun x => φ n x - Ω.indicator v x) =
            Ω.indicator (fun x => φ n x - v x) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hφx : φ n x = 0 := zero_outside_of_tsupport_subset (Ω := Ω) (hφ_sub n) hx
          simp [hx, hφx]
      rw [Measure.restrict_univ, hEq,
        MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (s := Ω)
          (p := ENNReal.ofReal p) hΩ_meas]
      exact hφ_memLp.sub hw.memLp
    · have hEq :
          (fun n => eLpNorm (fun x => φ n x - Ω.indicator v x) (ENNReal.ofReal p) volume) =
            fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω) := by
        funext n
        have hFn :
            (fun x => φ n x - Ω.indicator v x) =
              Ω.indicator (fun x => φ n x - v x) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [hx]
          · have hφx : φ n x = 0 := zero_outside_of_tsupport_subset (Ω := Ω) (hφ_sub n) hx
            simp [hx, hφx]
        rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas]
      rw [Measure.restrict_univ, hEq]
      simpa using hφ_fun
    · intro n
      let ei : E := EuclideanSpace.single i (1 : ℝ)
      have hderiv_smooth :
          ContDiff ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ (φ n) x) ei) :=
        (hφ_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)
          |>.clm_apply contDiff_const
      have hderiv_memLp :
          MemLp (fun x => (fderiv ℝ (φ n) x) ei) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (hderiv_smooth.continuous.memLp_of_hasCompactSupport
          ((hφ_compact n).fderiv_apply (𝕜 := ℝ) _)).restrict Ω
      have hEq :
          (fun x => (fderiv ℝ (φ n) x) ei - G x i) =
            Ω.indicator (fun x => (fderiv ℝ (φ n) x) ei - hw.weakGrad x i) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [G, hx]
        · have hdx :
              (fderiv ℝ (φ n) x) ei = 0 := by
            simpa [ei] using
              fderiv_apply_zero_outside_of_tsupport_subset (Ω := Ω) (hf := hφ_smooth n)
                (hsub := hφ_sub n) hx i
          simp [G, hx, hdx]
      rw [Measure.restrict_univ, hEq,
        MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (s := Ω)
          (p := ENNReal.ofReal p) hΩ_meas]
      exact hderiv_memLp.sub (hw.weakGrad_component_memLp i)
    · have hEq :
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume) =
            fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
                (ENNReal.ofReal p) (volume.restrict Ω) := by
        funext n
        have hFn :
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i) =
              Ω.indicator
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [G, hx]
          · have hdx :
                (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) = 0 := by
              exact fderiv_apply_zero_outside_of_tsupport_subset (Ω := Ω) (hf := hφ_smooth n)
                (hsub := hφ_sub n) hx i
            simp [G, hx, hdx]
        rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas]
      rw [Measure.restrict_univ, hEq]
      have hEqSeq :
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω)) =
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.weakGrad x i)
                (ENNReal.ofReal p) (volume.restrict Ω)) := by
        funext n
        have hDiffAe :
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              =ᵐ[volume.restrict Ω]
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.weakGrad x i) := by
          filter_upwards [hcompΩ] with x hx
          simp [hx]
        exact eLpNorm_congr_ae hDiffAe
      rw [hEqSeq]
      simpa using hφ_grad i
noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := (((n : ℝ) + 1)⁻¹) / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hr_pos : 0 < (((n : ℝ) + 1)⁻¹ : ℝ) := by positivity
    nlinarith
end DeGiorgi


