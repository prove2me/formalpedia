-- Prove2me | Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
-- name    : DeGiorgi_SobolevSpace_Witnesses
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:38:58.912177+00:00
-- url     : https://prove2.me/theorems/e0bdcbf3-3a38-57fe-b7dd-ba89785822e5
-- title:
--   Witnesses
-- statement:
--   Definitions and structural lemmas for Witnesses, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Theorems.hex_40.hex_48.Thm_DeGiorgi_HasWeakPartialDeriv_mul_smooth
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def MemW1p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemLp f p (μ.restrict Ω) ∧
  ∀ i : Fin d, ∃ g : E → ℝ,
    MemLp g p (μ.restrict Ω) ∧ HasWeakPartialDeriv i g f Ω
structure MemW1pWitness (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) where
  /-- The function itself lies in `L^p(Ω)`. -/
  memLp : MemLp f p (μ.restrict Ω)
  /-- The weak gradient field. -/
  weakGrad : E → E
  /-- Each weak-gradient component lies in `L^p(Ω)`. -/
  weakGrad_component_memLp : ∀ i : Fin d,
    MemLp (fun x => weakGrad x i) p (μ.restrict Ω)
  /-- The displayed gradient is indeed a weak gradient. -/
  isWeakGrad : HasWeakGrad weakGrad f Ω
abbrev MemH1 (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  MemW1p 2 f Ω μ
def MemW01p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemW1p p f Ω μ ∧
  ∃ (hw : MemW1pWitness p f Ω μ) (φ : ℕ → E → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (μ.restrict Ω))
        atTop (nhds 0)
abbrev MemH01 (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  MemW01p 2 f Ω μ
noncomputable def MemW1p.someWitness
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : MemW1p p f Ω μ) :
    MemW1pWitness p f Ω μ := by
  rcases hf with ⟨hf_memLp, hf_grad⟩
  choose g hg_memLp hg_weak using hf_grad
  let G : E → E := fun x => WithLp.toLp 2 fun i => g i x
  exact
    { memLp := hf_memLp
      weakGrad := G
      weakGrad_component_memLp := hg_memLp
      isWeakGrad := hg_weak }
noncomputable def MemW1pWitness.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    MemW1pWitness 2 (fun x => u x + v x) Ω where
  memLp := hu.memLp.add hv.memLp
  weakGrad := fun x => hu.weakGrad x + hv.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.add_def] using (hu.weakGrad_component_memLp i).add (hv.weakGrad_component_memLp i)
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hv_eq := hv.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hv_int : Integrable (fun x => v x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hv_loc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hv_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hgv_int : Integrable (fun x => hv.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgv_loc : LocallyIntegrable (fun x => hv.weakGrad x i) (volume.restrict Ω) :=
        (hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgv_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hfun :
        (fun x => (u x + v x) * (fderiv ℝ φ x) ei) =
          (fun x => u x * (fderiv ℝ φ x) ei + v x * (fderiv ℝ φ x) ei) := by
      ext x
      ring
    have hgrad :
        (fun x => (hu.weakGrad x i + hv.weakGrad x i) * φ x) =
          (fun x => hu.weakGrad x i * φ x + hv.weakGrad x i * φ x) := by
      ext x
      ring
    calc
      ∫ x in Ω, (u x + v x) * (fderiv ℝ φ x) ei
          = (-∫ x in Ω, hu.weakGrad x i * φ x) + (-∫ x in Ω, hv.weakGrad x i * φ x) := by
            rw [hfun, integral_add hu_int hv_int, hu_eq, hv_eq]
      _ = -((∫ x in Ω, hu.weakGrad x i * φ x) + (∫ x in Ω, hv.weakGrad x i * φ x)) := by
            ring
      _ = -∫ x in Ω, (hu.weakGrad x i * φ x + hv.weakGrad x i * φ x) := by
            rw [integral_add hgu_int hgv_int]
      _ = -∫ x in Ω, ((fun x => hu.weakGrad x + hv.weakGrad x) x i * φ x) := by
            congr 2
            ext x
            simpa [Pi.add_apply] using (congrFun hgrad x).symm
noncomputable def MemW1pWitness.restrict
    {p : ℝ≥0∞} {Ω Ω' : Set E} {f : E → ℝ}
    (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω)
    (hw : MemW1pWitness p f Ω) :
    MemW1pWitness p f Ω' where
  memLp := hw.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := by
    intro i
    exact (hw.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)
  isWeakGrad := by
    intro i
    exact HasWeakPartialDeriv.restrict hΩ' hsub (hw.isWeakGrad i)
noncomputable def MemW1pWitness.smul
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (c : ℝ) :
    MemW1pWitness 2 (fun x => c * u x) Ω where
  memLp := hu.memLp.const_mul c
  weakGrad := fun x => c • hu.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using (hu.weakGrad_component_memLp i).const_mul c
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    calc
      ∫ x in Ω, (c * u x) * (fderiv ℝ φ x) ei
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) ei) := by
              congr with x
              ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) ei := by
            rw [integral_const_mul]
      _ = c * (-∫ x in Ω, hu.weakGrad x i * φ x) := by rw [hu_eq]
      _ = -(c * ∫ x in Ω, hu.weakGrad x i * φ x) := by ring
      _ = -∫ x in Ω, c * (hu.weakGrad x i * φ x) := by
            rw [integral_const_mul]
      _ = -∫ x in Ω, (c * hu.weakGrad x i) * φ x := by
            congr 2
            ext x
            ring
      _ = -∫ x in Ω, ((fun x => c • hu.weakGrad x) x i * φ x) := by
            simp [smul_eq_mul]
noncomputable def MemW1pWitness.mul_smooth_bounded_p
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hw : MemW1pWitness p u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    MemW1pWitness p (fun x => η x * u x) Ω where
  memLp := by
    let _ := hC₀
    let _ := hC₁
    refine MemLp.of_le_mul (g := u) (c := C₀) hw.memLp ?_ ?_
    · exact hη.continuous.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        calc
          ‖η x * u x‖ = |η x| * ‖u x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
          _ ≤ C₀ * ‖u x‖ := by
            gcongr
            exact hη_bound x
  weakGrad := fun x =>
    η x • hw.weakGrad x +
      (show E from WithLp.toLp 2 fun i => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
  weakGrad_component_memLp := by
    intro i
    have hfirst : MemLp (fun x => η x * hw.weakGrad x i) p (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := fun x => hw.weakGrad x i) (c := C₀)
        (hw.weakGrad_component_memLp i) ?_ ?_
      · exact hη.continuous.aestronglyMeasurable.mul
          (hw.weakGrad_component_memLp i).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖η x * hw.weakGrad x i‖ = |η x| * ‖hw.weakGrad x i‖ := by
              rw [norm_mul, Real.norm_eq_abs]
            _ ≤ C₀ * ‖hw.weakGrad x i‖ := by
              gcongr
              exact hη_bound x
    have hderiv_cont : Continuous (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    have hsecond :
        MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) p
          (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := u) (c := C₁) hw.memLp ?_ ?_
      · exact hderiv_cont.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖
                = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := by
                    rw [norm_mul]
            _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                  gcongr
                  simpa using (ContinuousLinearMap.le_opNorm (fderiv ℝ η x)
                    (EuclideanSpace.single i (1 : ℝ)))
            _ ≤ C₁ * ‖u x‖ := by
                  gcongr
                  exact hη_grad_bound x
    simpa [Pi.add_def] using hfirst.add hsecond
  isWeakGrad := by
    intro i
    simpa using HasWeakPartialDeriv.mul_smooth hΩ
      (hf := hw.isWeakGrad i) hη
      (hw.memLp.locallyIntegrable hp)
      ((hw.weakGrad_component_memLp i).locallyIntegrable hp)
noncomputable def MemW1pWitness.of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW1pWitness p f Set.univ where
  memLp := hf.continuous.memLp_of_hasCompactSupport hf_supp
  weakGrad := fun x =>
    WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
  weakGrad_component_memLp := by
    intro i
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact hderiv_smooth.continuous.memLp_of_hasCompactSupport (hf_supp.fderiv_apply (𝕜 := ℝ) _)
  isWeakGrad := by
    intro i
    simpa [PiLp.toLp_apply] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i)
        (f := f) isOpen_univ (hf.of_le (by norm_cast)))
end DeGiorgi


