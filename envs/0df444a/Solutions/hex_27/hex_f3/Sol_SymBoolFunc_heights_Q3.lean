-- Prove2me | solution 1 for SymBoolFunc.heights_Q3
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:02.511348+00:00
-- url     : https://prove2.me/submissions/4e2a1f32-ca27-43cf-bec7-7249c9d1c55a

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem cEta_le : cEta ≤ 1 / 400 := by
  unfold cEta; have := min_le_left 1 cOne; linarith

theorem heights_Q3__sol {M ℓ L V h τ : ℝ} {dA : ℕ} (hℓ1 : 1 < ℓ) (hMℓ : M ≤ Real.exp ℓ)
    (hM : 2 ≤ M) (hLM : L ≤ M * ℓ) (hV : V ≤ Real.exp (hgtC1 * L))
    (hdA1 : 1 ≤ dA) (hdA : (dA : ℝ) ≤ 2 * CDeg * M ^ 2 * ℓ) (hτ : 4 * cEta / M ≤ τ)
    (hhC : h ≤ standingConsts.Ch * ℓ) :
    V * Real.sqrt dA * Real.exp (h + 4 * h / τ) * (4 / τ ^ 2) ≤
      Real.exp (hgtCf * (M * ℓ)) := by
  have hcη := cEta_pos
  have hcη1 := cEta_le
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hℓe : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  have hMℓ1 : 1 ≤ M * ℓ := by nlinarith
  have hℓMℓ : ℓ ≤ M * ℓ := by nlinarith
  have hdA1' : (1 : ℝ) ≤ dA := by exact_mod_cast hdA1
  have hsq : Real.sqrt dA ≤ 2 * CDeg * Real.exp (3 * ℓ) := by
    have e3 : Real.exp (3 * ℓ) = Real.exp ℓ ^ 2 * Real.exp ℓ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    calc Real.sqrt dA ≤ dA := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
      _ ≤ 2 * CDeg * M ^ 2 * ℓ := hdA
      _ ≤ 2 * CDeg * Real.exp ℓ ^ 2 * Real.exp ℓ := by gcongr
      _ = _ := by rw [e3]; ring
  have hinvτ : 1 / τ ≤ M / (4 * cEta) := by
    rw [div_le_div_iff₀ hτ0 (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hτ; linarith
  have h4h : 4 * h / τ ≤ standingConsts.Ch / cEta * (M * ℓ) := by
    calc 4 * h / τ = 4 * h * (1 / τ) := by ring
      _ ≤ 4 * (standingConsts.Ch * ℓ) * (M / (4 * cEta)) := by gcongr
      _ = _ := by field_simp
  have hτ2 : 4 / τ ^ 2 ≤ Real.exp (2 * ℓ) / (4 * cEta ^ 2) := by
    have h1 : 4 / τ ^ 2 = 4 * (1 / τ) ^ 2 := by ring
    have h2 : M ^ 2 ≤ Real.exp (2 * ℓ) := by
      rw [show (2 * ℓ) = ((2 : ℕ) : ℝ) * ℓ by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) hMℓ 2
    rw [h1]
    calc 4 * (1 / τ) ^ 2 ≤ 4 * (M / (4 * cEta)) ^ 2 := by gcongr
      _ = M ^ 2 / (4 * cEta ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have hlog1 : 0 ≤ Real.log (2 * CDeg) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (1 / (4 * cEta ^ 2)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  calc V * Real.sqrt dA * Real.exp (h + 4 * h / τ) * (4 / τ ^ 2) ≤
      Real.exp (hgtC1 * L) * (2 * CDeg * Real.exp (3 * ℓ)) *
        Real.exp (standingConsts.Ch * ℓ + standingConsts.Ch / cEta * (M * ℓ)) *
          (Real.exp (2 * ℓ) / (4 * cEta ^ 2)) := by gcongr
    _ = Real.exp (hgtC1 * L + Real.log (2 * CDeg) + 3 * ℓ +
          (standingConsts.Ch * ℓ + standingConsts.Ch / cEta * (M * ℓ)) + 2 * ℓ +
          Real.log (1 / (4 * cEta ^ 2))) := by
        simp only [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 2 * CDeg),
          Real.exp_log (by positivity : (0 : ℝ) < 1 / (4 * cEta ^ 2))]
        field_simp
    _ ≤ Real.exp (hgtCf * (M * ℓ)) := by
        apply Real.exp_le_exp.mpr
        have hC1 := hgtC1_ge
        have hc1 := cOne_pos
        have h1 : hgtC1 * L ≤ hgtC1 * (M * ℓ) :=
          mul_le_mul_of_nonneg_left hLM (le_trans (by positivity) hC1)
        have h2 := mul_le_mul_of_nonneg_left hMℓ1 hlog1
        have h3 := mul_le_mul_of_nonneg_left hMℓ1 hlog2
        have h4 := mul_le_mul_of_nonneg_left hℓMℓ hCh.le
        unfold hgtCf
        nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.heights_Q3__sol := @SymBoolFunc.heights_Q3__sol
