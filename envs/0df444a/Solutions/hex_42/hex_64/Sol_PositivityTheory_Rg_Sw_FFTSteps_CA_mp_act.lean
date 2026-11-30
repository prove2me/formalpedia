-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mp_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:07:30.737581+00:00
-- url     : https://prove2.me/submissions/3ea67f92-2860-48cd-a641-32d4266d0dc7

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_ab.hex_a5.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_det_actL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) :
    MeasurePreserving (act (n := n) u) volume volume := by
  set f : (Fin m → Fin n → ℂ) →ₗ[ℝ] (Fin m → Fin n → ℂ) := (actL (n := n) u).restrictScalars ℝ with hf
  have hn : ((Complex.normSq u.det : ℝ) : ℂ) = 1 := by
    have h := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    rw [Complex.normSq_eq_conj_mul_self]; exact h
  have hn' : Complex.normSq u.det = 1 := by exact_mod_cast hn
  have hdet : LinearMap.det f = 1 := by
    rw [hf, LinearMap.det_restrictScalars, det_actL, map_pow, Algebra.norm_complex_apply, hn', one_pow]
  have hfe : (act (n := n) u) = ⇑f := rfl
  have : (volume : Measure (Fin n → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Fin m → Fin n → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [hfe]
  refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; norm_num), hdet]
  simp
end PositivityTheory.Rg.Sw.FFTSteps.CA
