-- Prove2me | solution 1 for H1000Line.zball_sound
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:16:48.7452+00:00
-- url     : https://prove2.me/submissions/35607e4f-23c8-49c3-b688-8448230f350d

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_45.hex_81.Def_ArdaRH65K_Turing121_ArctanTaylor
import Definitions.hex_6b.hex_7b.Def_ArdaRH65K_Turing121_DiffractionCore
import Definitions.hex_13.hex_8e.Def_ArdaRH65K_Turing121_DlvpTheta
import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_d4.hex_97.Def_ArdaRH65K_Turing121_H1000Phase
import Definitions.hex_55.hex_2a.Def_ArdaRH65K_Turing121_H1000Point
import Definitions.hex_47.hex_ff.Def_ArdaRH65K_Turing121_KernelGammaEnvelope
import Definitions.hex_bf.hex_16.Def_ArdaRH65K_Turing121_Probes_ArbEconomics_Zeta
import Definitions.hex_e7.hex_43.Def_ArdaRH65K_Turing121_RHInBoxAnalytic
import Definitions.hex_b4.hex_31.Def_ArdaRH65K_Turing121_StripRepr
import Definitions.hex_17.hex_2a.Def_ArdaRH65K_Turing121_StripReprR1
import Definitions.hex_04.hex_96.Def_ArdaRH65K_Turing121_TuringBand
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Mathlib
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.IntervalCases
import Theorems.hex_73.hex_8f.Thm_ArbEcon_OrderK_corr_eq
import Theorems.hex_c8.hex_6d.Thm_ArbEcon_OrderK_remOdd_sound
import Theorems.hex_58.hex_1b.Thm_ArbEcon_OrderK_zeta_ballK
namespace ArbEcon
end ArbEcon
namespace ArbEcon.OrderK
end ArbEcon.OrderK
/-  H1000Point.lean -- the point record and the pieces of the on-line sign certificate (lane
    h1000-prep; consumed by `H1000Line`).

    `LinePt` (height `t = tn / 2^tq`, EM cut, evaluator states, remainder and phase hints, claimed
    sign) and the kernel-evaluable pieces of `ptCheck`: the Dirichlet chunks `dirOk`
    (`ArbEcon.chunk_sound`), the integer zeta ball `zcX, zrX, zcY, zrY` at scale `zW`
    (`zball_sound`, from `EMZetaHighEval.zeta_ballK`, `EMZetaHighCheck.corr_eq`, `remOdd_sound`), the
    shifted phase interval `thLo, thHi` and its `trig` (`trig_phase`, from `H1000Phase.phase_sound` and
    `ArbEcon.trig_sound`), the product ball `sCtr ± sRad` of `S · 2^64 · W` (`s_ball`), and the
    positive magnitude factor of `gLine` (`gLine_eq_mag_mul`).

    Trust: axioms [propext, Classical.choice, Quot.sound] (AxiomGuardH1000Line.lean); no `sorry`.
    conjecture1_proved = False.
-/



open Real Filter Topology
open ArbEcon ArbEcon.OrderK

namespace H1000Line

noncomputable section

/-! ## E. The point record, the Dirichlet chunks and the integer zeta ball. -/























/-- Scaling a ball by a positive factor. -/
theorem ball_scale {v c r K : ℝ} (hK : 0 < K) (h : |v - c| ≤ r) : |v * K - c * K| ≤ r * K := by
  rw [← sub_mul, abs_mul, abs_of_pos hK]
  exact mul_le_mul_of_nonneg_right h hK.le



/-! ## F. The product ball and the sign test. -/



























end

end H1000Line


/-  H1000Point.lean -- the point record and the pieces of the on-line sign certificate (lane
    h1000-prep; consumed by `H1000Line`).

    `LinePt` (height `t = tn / 2^tq`, EM cut, evaluator states, remainder and phase hints, claimed
    sign) and the kernel-evaluable pieces of `ptCheck`: the Dirichlet chunks `dirOk`
    (`ArbEcon.chunk_sound`), the integer zeta ball `zcX, zrX, zcY, zrY` at scale `zW`
    (`zball_sound`, from `EMZetaHighEval.zeta_ballK`, `EMZetaHighCheck.corr_eq`, `remOdd_sound`), the
    shifted phase interval `thLo, thHi` and its `trig` (`trig_phase`, from `H1000Phase.phase_sound` and
    `ArbEcon.trig_sound`), the product ball `sCtr ± sRad` of `S · 2^64 · W` (`s_ball`), and the
    positive magnitude factor of `gLine` (`gLine_eq_mag_mul`).

    Trust: axioms [propext, Classical.choice, Quot.sound] (AxiomGuardH1000Line.lean); no `sorry`.
    conjecture1_proved = False.
-/



open Real Filter Topology
open ArbEcon ArbEcon.OrderK

section
namespace H1000Line
end H1000Line
open H1000Line

noncomputable section

/-! ## E. The point record, the Dirichlet chunks and the integer zeta ball. -/


























theorem solution (p : LinePt) (hN : 2 ≤ p.N)
    (h1 : Inv (cfg64 p.tn p.tq) (tOf p) (p.N - 1) p.s1) (h2 : Inv (cfg64 p.tn p.tq) (tOf p) p.N p.s2)
    (hR : (remP p).1 = true) (hED : 0 < (remP p).2.2) :
    (0 : ℝ) < (zW p : ℝ) ∧
    |(riemannZeta (sOf (tOf p))).re * (zW p : ℝ) - (zcX p : ℝ)| ≤ (zrX p : ℝ) ∧
    |(riemannZeta (sOf (tOf p))).im * (zW p : ℝ) - (zcY p : ℝ)| ≤ (zrY p : ℝ) := by
  have hu : 0 < 2 ^ p.tq := Nat.two_pow_pos _
  have ht' : tOf p = (p.tn : ℝ) / ((2 ^ p.tq : ℕ) : ℝ) := by simp [tOf]
  obtain ⟨hcre, hcim⟩ := corr_eq 6 (2 ^ p.tq) p.tn p.N (by norm_num) (by norm_num) hu (by omega)
    (tOf p) ht'
  have hE := remOdd_sound 6 p.N (by norm_num) (by omega) (2 ^ p.tq) p.tn hu (tOf p) ht' p.Q p.r hR
  have hball := zeta_ballK (cfg64 p.tn p.tq) 6 (tOf p) p.N hN p.s1 p.s2 h1 h2 _ hE _ _ hcre hcim
  have hP : (cfg64 p.tn p.tq).P = 64 := rfl
  rw [hP] at hball
  obtain ⟨hre, him⟩ := hball
  -- names for the integer data
  have hremP : remOdd 6 (2 ^ p.tq) p.tn p.N p.Q p.r = remP p := rfl
  have hcorP : corrData 6 (2 ^ p.tq) p.tn p.N = corP p := rfl
  rw [hremP, hcorP] at hre him
  simp only [zW, zcX, zrX, zcY, zrY]
  set BreN := (corP p).1 with hBreN
  set BimN := (corP p).2.1 with hBimN
  set BD := (corP p).2.2 with hBD
  set EN := (remP p).2.1 with hEN
  set ED := (remP p).2.2 with hEDdef
  -- positivity of BD (as in `checkCore_sound`)
  have hBDpos : (0 : ℝ) < (BD : ℝ) := by
    have e : (BD : ℝ) = 2 * (((2 ^ p.tq : ℕ) : ℝ) * (2 ^ p.tq : ℕ) + (2 * p.tn) * (2 * p.tn))
        * ((Lbeta : ℝ) * (2 * (2 ^ p.tq : ℕ) * p.N) ^ (2 * 6 - 1)) := by
      simp only [hBD, corP, corrData]; push_cast; ring
    rw [e]
    have hL : (0 : ℝ) < (Lbeta : ℝ) := by norm_num [Lbeta]
    have hNR : (0 : ℝ) < p.N := by exact_mod_cast (show 0 < p.N by omega)
    positivity
  have hEDR : (0 : ℝ) < (ED : ℝ) := by exact_mod_cast hED
  have hK : (0 : ℝ) < (BD : ℝ) * ED := mul_pos hBDpos hEDR
  have hWpos : (0 : ℝ) < ((2 ^ 64 * BD * ED : ℤ) : ℝ) := by push_cast; positivity
  refine ⟨hWpos, ?_, ?_⟩
  · have hs := ball_scale hK hre
    have hnat1 : ((BreN.natAbs : ℤ) : ℝ) = |(BreN : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    have hnat2 : ((BimN.natAbs : ℤ) : ℝ) = |(BimN : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    push_cast [hnat1, hnat2]
    rw [abs_div, abs_div, abs_of_pos hBDpos] at hs
    have e1 : (riemannZeta (sOf (tOf p))).re * 2 ^ 64 * ((BD : ℝ) * ED)
        = (riemannZeta (sOf (tOf p))).re * (2 ^ 64 * (BD : ℝ) * ED) := by ring
    rw [e1] at hs
    convert hs using 2
    · field_simp
      ring
    · field_simp
      ring
  · have hs := ball_scale hK him
    have hnat1 : ((BreN.natAbs : ℤ) : ℝ) = |(BreN : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    have hnat2 : ((BimN.natAbs : ℤ) : ℝ) = |(BimN : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    push_cast [hnat1, hnat2]
    rw [abs_div, abs_div, abs_of_pos hBDpos] at hs
    have e1 : (riemannZeta (sOf (tOf p))).im * 2 ^ 64 * ((BD : ℝ) * ED)
        = (riemannZeta (sOf (tOf p))).im * (2 ^ 64 * (BD : ℝ) * ED) := by ring
    rw [e1] at hs
    convert hs using 2
    · field_simp
      ring
    · field_simp
      ring
