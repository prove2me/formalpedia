-- Prove2me | solution 1 for DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:40:30.143386+00:00
-- url     : https://prove2.me/submissions/df2aa789-3101-4fdf-a180-335feddbbede

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ Ω) :
    MemW01p p f Ω := by
  let _ := (inferInstance : NeZero d)
  let hw : MemW1pWitness p f Ω :=
    { memLp := (hf.continuous.memLp_of_hasCompactSupport hf_supp).restrict Ω
      weakGrad := fun x =>
        WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
      weakGrad_component_memLp := by
        intro i
        have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
            (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
          (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
        exact (hderiv_smooth.continuous.memLp_of_hasCompactSupport
          (hf_supp.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
      isWeakGrad := by
        intro i
        simpa [PiLp.toLp_apply] using
          (HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i)
            (f := f) hΩ (hf.of_le (by norm_cast))) }
  refine ⟨hw.memW1p, hw, fun _ => f, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hf
  · intro n
    exact hf_supp
  · intro n
    exact hf_sub
  · simp
  · intro i
    simp [hw]
end DeGiorgi
