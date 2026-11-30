-- Prove2me | solution 1 for BookProof.ScalaronFiberFL.norm_xCc_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-22T18:29:41.829084+00:00
-- url     : https://prove2.me/submissions/4bac45fe-bdd7-4177-814b-846aacdf6b50

-- Generated from ChapterScalaronFiberFL.lean — theorem BookProof.ScalaronFiberFL.norm_xCc_sq_le
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_cf.hex_01.Def_ChapterSchrodingerCutoffEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.ScalaronEsa
open BookProof.ScalaronFiberFL



open MeasureTheory SchwartzMap
open BookProof.StrichartzWave
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallEsaSemibounded BookProof.WallEsaBddBelow
open BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.SchrodingerCutoff BookProof.FriedrichsExtension

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (W : WallPot) (s : ℝ)
theorem sf83_int (f : ccSchwartz ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    Integrable fun x => W x * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 := by
  have hf : HasCompactSupport (((f : 𝓢(ℝ, ℂ))) : ℝ → ℂ) := f.2
  have hc : HasCompactSupport (fun x => ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2) :=
    hf.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact (hW.mul ((f : 𝓢(ℝ, ℂ)).continuous.norm.pow 2)).integrable_of_hasCompactSupport hc.mul_left

theorem solution (W : WallPot) (s : ℝ) (hs : 0 ≤ s) (f : ccSchwartz ℝ) :
    ‖xCc (ccEquiv ℝ f)‖ ^ 2 ≤ 4 * quadForm (W.ham s) (ccEquiv ℝ f) := by
  have hxe : xCc (ccEquiv ℝ f) = (mulCc (fun x : ℝ => x) contDiff_id f).toLp 2 := by
    simp [xCc, opCc]
  have hnorm : ‖xCc (ccEquiv ℝ f)‖ ^ 2 = ∫ x, x ^ 2 * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 := by
    rw [hxe, SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have hpt : ∀ x : ℝ, ‖(mulCc (fun x : ℝ => x) contDiff_id f) x‖ ^ (2:ℝ) =
        x ^ 2 * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 := by
      intro x
      change ‖((x : ℝ) : ℂ) * (f : 𝓢(ℝ, ℂ)) x‖ ^ (2:ℝ) = _
      rw [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [hpt]
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    exact integral_nonneg fun x => by positivity
  have hint1 := sf83_int f (W := fun x : ℝ => x ^ 2) (continuous_pow 2)
  have hint2 := sf83_int f (W := fun x : ℝ => 4 * W.pot s x)
    (continuous_const.mul (W.pot_smooth s).continuous)
  have hmono : ∫ x, x ^ 2 * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 ≤
      ∫ x, (4 * W.pot s x) * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 := by
    refine integral_mono hint1 hint2 (fun x => mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := W.nonneg x
    simp only [WallPot.pot]
    nlinarith
  have h4 : ∫ x, (4 * W.pot s x) * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 =
      4 * ∫ x, W.pot s x * ‖(f : 𝓢(ℝ, ℂ)) x‖ ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have hd := integral_deriv_nonneg f
  rw [hnorm, ham_quadForm]
  linarith
