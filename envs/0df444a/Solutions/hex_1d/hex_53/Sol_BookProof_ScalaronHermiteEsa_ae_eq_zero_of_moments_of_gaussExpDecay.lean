-- Prove2me | solution 1 for BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:19:30.839403+00:00
-- url     : https://prove2.me/submissions/3e41c3cd-fc2a-45e8-9c5a-8c855440e2a0

-- Generated from ChapterScalaronHermiteEsa.lean — solution of BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Theorems.hex_b9.hex_03.Thm_BookProof_ScalaronHermiteEsa_fourier_gaussD_mul_eq_zero_of_gaussExpDecay
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.ScalaronHermiteEsa




open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {u : Vd d → ℂ} (hu : GaussExpDecay u)
    (hmom : ∀ p : MvPolynomial (Fin d) ℂ, ∫ x : Vd d, pgFun p x * u x = 0) :
    ∀ᵐ x : Vd d, u x = 0 := by

  have hv : Integrable (fun x : Vd d => ((gaussD x : ℝ) : ℂ) * u x) := by
    have h0 := hu 0
    simpa only [zero_mul, Real.exp_zero, one_mul] using h0
  have hzero := ae_eq_zero_of_fourier_eq_zero hv
    (fun w => fourier_gaussD_mul_eq_zero_of_gaussExpDecay hu hmom w)
  filter_upwards [hzero] with x hx
  have hne : ((gaussD x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (gaussD_pos x)
  exact (mul_eq_zero.mp hx).resolve_left hne
