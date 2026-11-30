-- Prove2me | solution 1 for Auto.aux_sd_integrable_shear_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:10.928243+00:00
-- url     : https://prove2.me/submissions/802a8c89-3b11-4fe7-bbc4-a575f73607cc

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi) (t : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      psi z.2 * (f (z.1 - t * z.2) - f z.1)) := by
  let P : ℝ × ℝ → ℝ := fun z => psi z.2 * f (z.1 - t * z.2)
  let Q : ℝ × ℝ → ℝ := fun z => psi z.2 * f z.1
  have hPmeas : AEStronglyMeasurable P ((volume : Measure ℝ).prod volume) := by
    exact ((hpsim.comp measurable_snd).aestronglyMeasurable.mul
      (hfm.comp (measurable_fst.sub (measurable_const.mul measurable_snd))).aestronglyMeasurable)
  have hP : Integrable P ((volume : Measure ℝ).prod volume) := by
    rw [integrable_prod_iff' hPmeas]
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · dsimp [P]
      simpa [mul_comm] using (hf.comp_sub_right (t * y)).mul_const (psi y)
    · have hnorm (y : ℝ) :
          (∫ x : ℝ, ‖P (x, y)‖) = ‖psi y‖ * ∫ x : ℝ, ‖f x‖ := by
        dsimp [P]
        simp only [abs_mul]
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun x : ℝ => ‖f x‖) (t * y)
      convert hpsi.norm.const_mul (∫ x : ℝ, ‖f x‖) using 1
      ext y
      rw [hnorm]
      ring
  have hQ : Integrable Q ((volume : Measure ℝ).prod volume) := by
    simpa [Q, mul_comm] using hf.mul_prod hpsi
  have hdiff : Integrable (fun z : ℝ × ℝ =>
      psi z.2 * (f (z.1 - t * z.2) - f z.1)) ((volume : Measure ℝ).prod volume) := by
    convert hP.sub hQ using 1
    funext z
    dsimp [P, Q]
    ring
  simpa only [Measure.volume_eq_prod] using hdiff
end Auto
