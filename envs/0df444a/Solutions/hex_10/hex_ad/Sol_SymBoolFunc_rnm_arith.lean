-- Prove2me | solution 1 for SymBoolFunc.rnm_arith
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:14.288128+00:00
-- url     : https://prove2.me/submissions/b84bef0e-b82d-4d6e-9e31-a35bc4dd3606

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem rnm_tau {M ℓ CA Cq ND A τ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hCA : 0 < CA)
    (hCq2 : 36 * CA ≤ Cq) (hND1 : Cq * M * ℓ ≤ ND) (hA : CA * M ^ 2 * ℓ = A)
    (hτ : τ = ND / (36 * A)) : 1 / M ≤ τ := by
  have hA0 : 0 < A := by rw [← hA]; positivity
  rw [hτ, div_le_div_iff₀ hM (by positivity), ← hA]
  have h1 : 36 * CA * (M * ℓ) ≤ Cq * (M * ℓ) := mul_le_mul_of_nonneg_right hCq2 (by positivity)
  have h2 : 36 * (CA * M ^ 2 * ℓ) = 36 * CA * (M * ℓ) * M := by ring
  rw [h2]
  have : Cq * (M * ℓ) * M ≤ ND * M := by
    have := mul_le_mul_of_nonneg_right hND1 hM.le; linarith
  nlinarith

theorem rnm_alpha {ND A B α₂ : ℝ} (hND0 : 0 < ND) (hB600 : 600 * B ≤ ND)
    (hα₂ : ND ≤ A * α₂ + 2 * B) (hA0 : 0 < A) :
    299 / 300 * ND ≤ A * α₂ ∧ 0 ≤ α₂ ∧ 16 * (ND / (36 * A)) ≤ α₂ := by
  have h1 : 299 / 300 * ND ≤ A * α₂ := by linarith
  have h2 : 0 ≤ α₂ := by
    by_contra h; push Not at h
    have : A * α₂ < 0 := mul_neg_of_pos_of_neg hA0 h
    linarith
  refine ⟨h1, h2, ?_⟩
  rw [show 16 * (ND / (36 * A)) = 4 / 9 * ND / A by field_simp; ring, div_le_iff₀ hA0]
  linarith

theorem rnm_CH {CH CA Cq Λ' : ℝ} (hCH : 0 ≤ CH) (hCA : 0 < CA)
    (h5 : 600 * CH * CA ^ 2 ≤ Λ' * Cq ^ 3) :
    4 * CH ≤ 299 * (Λ' * Cq ^ 3) / (43200 * CA ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hCH (sq_nonneg CA)]

theorem rnm_ntα {M ℓ Λ' n CA Cq ND α₂ A τ : ℝ} (hM0 : 0 < M) (hℓ0 : 0 < ℓ) (hCA : 0 < CA)
    (hCq0 : 0 < Cq) (hΛ0 : 0 < Λ') (hND1 : Cq * M * ℓ ≤ ND) (hND0 : 0 < ND)
    (hn : M ^ 3 * (Λ' * ℓ) ≤ n) (hA : CA * M ^ 2 * ℓ = A) (hA0 : 0 < A)
    (hτdef : τ = ND / (36 * A)) (hα₂A : 299 / 300 * ND ≤ A * α₂) :
    299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) / (36 * CA ^ 2) ≤ n * τ * α₂ := by
  rw [hτdef, show n * (ND / (36 * A)) * α₂ = n * ND * (A * α₂) / (36 * A ^ 2) by
    field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hn0 : 0 ≤ n := le_trans (by positivity) hn
  have hnND : M ^ 3 * (Λ' * ℓ) * (Cq * M * ℓ) ≤ n * ND :=
    mul_le_mul hn hND1 (by positivity) hn0
  have hAα : 299 / 300 * (Cq * M * ℓ) ≤ A * α₂ := by linarith
  have hprod : M ^ 3 * (Λ' * ℓ) * (Cq * M * ℓ) * (299 / 300 * (Cq * M * ℓ)) ≤
      n * ND * (A * α₂) :=
    mul_le_mul hnND hAα (by positivity) (mul_nonneg hn0 hND0.le)
  have e1 : 299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) * (36 * A ^ 2) =
      36 * CA ^ 2 * (M ^ 3 * (Λ' * ℓ) * (Cq * M * ℓ) * (299 / 300 * (Cq * M * ℓ))) := by
    rw [← hA]; ring
  rw [e1, mul_comm (n * ND * (A * α₂)) (36 * CA ^ 2)]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

theorem rnm_v {M ℓ Λ' n CA CH Cq ND T α₂ A B τ : ℝ} (hM0 : 0 < M) (hℓ0 : 0 < ℓ)
    (hCA : 0 < CA) (hCH : 0 < CH) (hCq0 : 0 < Cq) (hΛ0 : 0 < Λ')
    (h5 : 600 * CH * CA ^ 2 ≤ Λ' * Cq ^ 3) (hND1 : Cq * M * ℓ ≤ ND) (hND0 : 0 < ND)
    (hn : M ^ 3 * (Λ' * ℓ) ≤ n) (hA : CA * M ^ 2 * ℓ = A) (hA0 : 0 < A)
    (hτdef : τ = ND / (36 * A)) (hα₂A : 299 / 300 * ND ≤ A * α₂)
    (hB600 : 600 * B ≤ ND) (hTτ : 8 * T / τ ≤ ND / 4) :
    4 * CH * M ^ 2 * ℓ ^ 2 / (n * τ * α₂) + 8 * T / τ < ND - (A * (16 * τ) + 2 * B) := by
  have hlhs : 0.55 * ND ≤ ND - (A * (16 * τ) + 2 * B) := by
    rw [hτdef, show A * (16 * (ND / (36 * A))) = 4 / 9 * ND by field_simp; ring]
    linarith
  have hnτα := rnm_ntα hM0 hℓ0 hCA hCq0 hΛ0 hND1 hND0 hn hA hA0 hτdef hα₂A
  have hpos : 0 < 299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) / (36 * CA ^ 2) := by positivity
  have hCHb : 4 * CH * M ^ 2 * ℓ ^ 2 / (n * τ * α₂) ≤ ND / 4 := by
    refine (div_le_div_of_nonneg_left (by positivity) hpos hnτα).trans ?_
    rw [div_le_iff₀ hpos]
    have hND' : Cq * (M * ℓ) ≤ ND := by linarith [show Cq * M * ℓ = Cq * (M * ℓ) by ring]
    have h6 : Cq * (M * ℓ) / 4 * (299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) / (36 * CA ^ 2)) ≤
        ND / 4 * (299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) / (36 * CA ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have h7 : 4 * CH * M ^ 2 * ℓ ^ 2 ≤
        Cq * (M * ℓ) / 4 * (299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) / (36 * CA ^ 2)) := by
      rw [show Cq * (M * ℓ) / 4 * (299 / 300 * Cq ^ 2 * Λ' * (M * ℓ) / (36 * CA ^ 2)) =
        (M * ℓ) ^ 2 * (299 * (Λ' * Cq ^ 3) / (43200 * CA ^ 2)) by field_simp; ring,
        show 4 * CH * M ^ 2 * ℓ ^ 2 = (M * ℓ) ^ 2 * (4 * CH) by ring]
      exact mul_le_mul_of_nonneg_left (rnm_CH hCH.le hCA h5) (by positivity)
    linarith
  linarith

theorem rnm_arith__sol {M ℓ Λ' n r CA CB CT CH CL c₁ Cq ND Nα T α₂ : ℝ} (hM : 2 ≤ M) (hℓ : 1 ≤ ℓ)
    (hCA : 0 < CA) (hCB : 0 < CB) (hCH : 0 < CH) (hCL : 0 < CL) (hc₁ : 0 < c₁)
    (hCq1 : 600 * (CB + 1) ≤ Cq) (hCq2 : 36 * CA ≤ Cq)
    (hΛ1 : Cq + 3 ≤ Λ') (hΛ2 : 8 * CT / c₁ + 1 ≤ Λ') (hΛ3 : 32 * CT / (c₁ * Cq) ≤ Λ')
    (hΛ4 : 2592 * CL * CA ^ 2 / Cq ≤ Λ') (hΛ5 : 600 * CH * CA ^ 2 / Cq ^ 3 ≤ Λ')
    (hND1 : Cq * M * ℓ ≤ ND) (hND2 : ND < Cq * M * ℓ + 1) (hNα0 : 0 ≤ Nα) (hNα : Nα < ND)
    (hα₂ : ND ≤ CA * M ^ 2 * ℓ * α₂ + 2 * (CB * M * ℓ)) (hn : M ^ 3 * (Λ' * ℓ) ≤ n)
    (hT0 : 0 ≤ T) (hT : T ≤ CT * ℓ / (c₁ * Λ')) (hr : r = Λ' * ℓ * M) :
    1 / M ≤ ND / (36 * (CA * M ^ 2 * ℓ)) ∧
    16 * (ND / (36 * (CA * M ^ 2 * ℓ))) ≤ α₂ ∧
    Nα + 8 * T / (ND / (36 * (CA * M ^ 2 * ℓ))) < r ∧
    CL * (Nα + 8 * T / (ND / (36 * (CA * M ^ 2 * ℓ)))) *
        Real.log (α₂ / (ND / (36 * (CA * M ^ 2 * ℓ)))) ≤
      n * (ND / (36 * (CA * M ^ 2 * ℓ))) * α₂ ∧
    4 * CH * M ^ 2 * ℓ ^ 2 / (n * (ND / (36 * (CA * M ^ 2 * ℓ))) * α₂) +
        8 * T / (ND / (36 * (CA * M ^ 2 * ℓ))) <
      ND - (CA * M ^ 2 * ℓ * (16 * (ND / (36 * (CA * M ^ 2 * ℓ)))) + 2 * (CB * M * ℓ)) := by
  have hM0 : 0 < M := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hMℓ : 1 ≤ M * ℓ := by nlinarith
  have hCq0 : 0 < Cq := by linarith
  have hND0 : 0 < ND := lt_of_lt_of_le (mul_pos (mul_pos hCq0 hM0) hℓ0) hND1
  have hΛ0 : 0 < Λ' := by linarith
  have hMℓND : M * ℓ ≤ ND := by
    have : 1 * (M * ℓ) ≤ Cq * (M * ℓ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show Cq * M * ℓ = Cq * (M * ℓ) by ring]
  have hB600 : 600 * (CB * M * ℓ) ≤ ND := by
    have : 600 * CB * (M * ℓ) ≤ Cq * (M * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show 600 * (CB * M * ℓ) = 600 * CB * (M * ℓ) by ring,
      show Cq * M * ℓ = Cq * (M * ℓ) by ring]
  have hA0' : 0 < CA * M ^ 2 * ℓ := by positivity
  generalize hA : CA * M ^ 2 * ℓ = A at hα₂ hA0' ⊢
  have hA0 : 0 < A := hA0'
  generalize hB : CB * M * ℓ = B at hα₂ hB600 ⊢
  have h1 := rnm_tau hM0 hℓ0 hCA hCq2 hND1 hA rfl
  obtain ⟨hα₂A, hα₂0, h2⟩ := rnm_alpha hND0 hB600 hα₂ hA0
  generalize hτ : ND / (36 * A) = τ at h1 h2 ⊢
  have hτdef : τ = ND / (36 * A) := hτ.symm
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  -- `8 T / τ ≤ 8 M T ≤ 8 CT M ℓ/(c₁ Λ')`
  have hTτ : 8 * T / τ ≤ 8 * M * T := by
    rw [div_le_iff₀ hτ0]
    have h := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * M * T)
    have e : 8 * M * T * (1 / M) = 8 * T := by field_simp
    linarith
  have hMT : 8 * M * T ≤ 8 * CT * (M * ℓ) / (c₁ * Λ') := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 8 * M)
    calc 8 * M * T ≤ 8 * M * (CT * ℓ / (c₁ * Λ')) := this
      _ = 8 * CT * (M * ℓ) / (c₁ * Λ') := by ring
  have hMT1 : 8 * CT * (M * ℓ) / (c₁ * Λ') ≤ M * ℓ := by
    rw [div_le_iff₀ (by positivity)]
    have h8 : 8 * CT ≤ c₁ * Λ' := by
      have := (div_le_iff₀ hc₁).mp (show 8 * CT / c₁ ≤ Λ' by linarith)
      linarith [mul_comm Λ' c₁]
    have := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ M * ℓ)
    linarith [show 8 * CT * (M * ℓ) = M * ℓ * (8 * CT) by ring,
      show M * ℓ * (c₁ * Λ') = M * ℓ * (c₁ * Λ') by ring]
  have hMT2 : 8 * CT * (M * ℓ) / (c₁ * Λ') ≤ ND / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h32 : 32 * CT ≤ Λ' * (c₁ * Cq) := by rwa [div_le_iff₀ (by positivity)] at hΛ3
    have h3 : 32 * CT * (M * ℓ) ≤ Λ' * (c₁ * Cq) * (M * ℓ) :=
      mul_le_mul_of_nonneg_right h32 (by positivity)
    have h4 : Cq * (M * ℓ) * (c₁ * Λ') ≤ ND * (c₁ * Λ') :=
      mul_le_mul_of_nonneg_right (by linarith [show Cq * M * ℓ = Cq * (M * ℓ) by ring])
        (by positivity)
    nlinarith
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hr]
    have h5 : ND + M * ℓ ≤ (Cq + 2) * (M * ℓ) := by
      nlinarith [show Cq * M * ℓ = Cq * (M * ℓ) by ring]
    have h6 : (Cq + 2) * (M * ℓ) < Λ' * (M * ℓ) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    linarith [show Λ' * ℓ * M = Λ' * (M * ℓ) by ring]
  · have hD0 : 0 ≤ Nα + 8 * T / τ := by positivity
    have hD2 : Nα + 8 * T / τ ≤ 2 * ND := by linarith
    have hlog : Real.log (α₂ / τ) ≤ α₂ / τ := by
      rcases eq_or_lt_of_le hα₂0 with h | h
      · rw [← h, zero_div, Real.log_zero]
      · have := Real.log_le_sub_one_of_pos (div_pos h hτ0); linarith
    have hατ : α₂ / τ = 36 * A * α₂ / ND := by rw [hτdef]; field_simp
    have hstep1 : CL * (Nα + 8 * T / τ) * Real.log (α₂ / τ) ≤
        CL * (2 * ND) * (36 * A * α₂ / ND) := by
      rw [← hατ]
      rcases le_or_gt 0 (Real.log (α₂ / τ)) with hl | hl
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hD2 hCL.le) hlog hl (by positivity)
      · have : CL * (Nα + 8 * T / τ) * Real.log (α₂ / τ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hl.le
        exact this.trans (by positivity)
    have hstep2 : CL * (2 * ND) * (36 * A * α₂ / ND) = 72 * CL * A * α₂ := by
      field_simp; ring
    have key : 2592 * CL * A ^ 2 ≤ n * ND := by
      have h4 : 2592 * CL * CA ^ 2 ≤ Λ' * Cq := by rwa [div_le_iff₀ hCq0] at hΛ4
      have hn' : M ^ 3 * (Λ' * ℓ) * (Cq * M * ℓ) ≤ n * ND :=
        mul_le_mul hn hND1 (by positivity) (le_trans (by positivity) hn)
      rw [← hA]
      have e : 2592 * CL * (CA * M ^ 2 * ℓ) ^ 2 = 2592 * CL * CA ^ 2 * (M ^ 4 * ℓ ^ 2) := by ring
      have e2 : M ^ 3 * (Λ' * ℓ) * (Cq * M * ℓ) = Λ' * Cq * (M ^ 4 * ℓ ^ 2) := by ring
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ M ^ 4 * ℓ ^ 2)
      linarith
    have hstep3 : 72 * CL * A * α₂ ≤ n * τ * α₂ := by
      have e1 : 72 * CL * A * α₂ = (2592 * CL * A ^ 2) * α₂ / (36 * A) := by field_simp; ring
      rw [e1, hτdef, show n * (ND / (36 * A)) * α₂ = (n * ND) * α₂ / (36 * A) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right key hα₂0) (by positivity)
    linarith
  · exact rnm_v hM0 hℓ0 hCA hCH hCq0 hΛ0 (by rwa [div_le_iff₀ (by positivity)] at hΛ5) hND1
      hND0 hn hA hA0 hτdef hα₂A hB600 (hTτ.trans (hMT.trans hMT2))

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.rnm_arith__sol := @SymBoolFunc.rnm_arith__sol
