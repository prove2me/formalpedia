-- Prove2me | solution 1 for OAI.Cotype.uniform_drop_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:40:47.84964+00:00
-- url     : https://prove2.me/submissions/fe9a7a11-4c42-4aaa-9ef4-cc34ff1807fe

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality
import Definitions.hex_c1.hex_1f.Def_OAI_Analysis_Cotype_Rectangles
import Definitions.hex_6f.hex_bf.Def_OAI_Analysis_Cotype_BinaryRank
import Definitions.hex_d5.hex_30.Def_OAI_Analysis_Cotype_BiasedFourier
import Definitions.hex_53.hex_89.Def_OAI_Analysis_Cotype_Damping
import Definitions.hex_ab.hex_83.Def_OAI_Analysis_Cotype_WalshExactPairing
import Definitions.hex_cb.hex_0f.Def_OAI_Analysis_Cotype_WalshSymmetry
import Definitions.hex_b2.hex_21.Def_OAI_Analysis_Cotype_CubeCoordinateProjections
import Definitions.hex_39.hex_dc.Def_OAI_Analysis_Cotype_CubeFirstChaos
import Definitions.hex_10.hex_ea.Def_OAI_Analysis_Cotype_FrameOrbit
import Definitions.hex_ea.hex_93.Def_OAI_Analysis_Cotype_BinaryCoordinates
import Definitions.hex_2f.hex_61.Def_OAI_Analysis_Cotype_WalshFrameOrbit
import Definitions.hex_27.hex_b6.Def_OAI_Analysis_Cotype_FrameFeasibility
import Definitions.hex_29.hex_4c.Def_OAI_Analysis_Cotype_EquivariantLifts
import Definitions.hex_27.hex_bb.Def_OAI_Analysis_Cotype_DualAction
import Definitions.hex_10.hex_67.Def_OAI_Analysis_Cotype_EquivariantPairing
import Definitions.hex_73.hex_1f.Def_OAI_Analysis_Cotype_FrameLifts
import Definitions.hex_19.hex_e0.Def_OAI_Analysis_Cotype_L2MomentLifts
import Definitions.hex_31.hex_7e.Def_OAI_Analysis_Cotype_FiniteLevelTower
import Definitions.hex_36.hex_76.Def_OAI_Analysis_Cotype_WeightedCompact
import Definitions.hex_60.hex_b4.Def_OAI_Analysis_Cotype_CompactQuotient
import Definitions.hex_65.hex_dd.Def_OAI_Analysis_Cotype_GrowthTuplePairing
import Definitions.hex_17.hex_eb.Def_OAI_Analysis_Cotype_PatternPairing
import Definitions.hex_f4.hex_5d.Def_OAI_Analysis_Cotype_TaggedFrames
import Definitions.hex_d4.hex_11.Def_OAI_Analysis_Cotype_CoefficientTarget
import Definitions.hex_c9.hex_a0.Def_OAI_Analysis_Cotype_DampedPolynomial
import Definitions.hex_6d.hex_21.Def_OAI_Analysis_Cotype_GroupedPolynomial
import Definitions.hex_91.hex_88.Def_OAI_Analysis_Cotype_ProjectionCoefficients
import Definitions.hex_55.hex_ee.Def_OAI_Analysis_Cotype_PatternNormalization
import Definitions.hex_cd.hex_fd.Def_OAI_Analysis_Cotype_PatternProjections
import Definitions.hex_2f.hex_54.Def_OAI_Analysis_Cotype_DeletedTail
import Definitions.hex_3b.hex_f7.Def_OAI_Analysis_Cotype_ChebyshevBounds
import Definitions.hex_06.hex_0a.Def_OAI_Analysis_Cotype_ChebyshevTruncation
import Definitions.hex_6e.hex_6c.Def_OAI_Analysis_Cotype_BivariateSplit
import Definitions.hex_06.hex_95.Def_OAI_Analysis_Cotype_ProjectionDerivatives
import Definitions.hex_bb.hex_62.Def_OAI_Analysis_Cotype_MixedDerivative
import Definitions.hex_1c.hex_b6.Def_OAI_Analysis_Cotype_CoefficientCompactness
import Definitions.hex_92.hex_5f.Def_OAI_Analysis_Cotype_GrowthScalarData
import Definitions.hex_f8.hex_3d.Def_OAI_Analysis_Cotype_TaggedCoefficient
import Definitions.hex_09.hex_c4.Def_OAI_Analysis_Cotype_RankWalsh

open OAI OAI.Cotype
lemma h51_fastchain (m P j : ℕ) (w : ℕ → ℝ)
    (hfast : ∀ i, i < j → 2 * w (P - 2*m*i) < w (P - 2*m*i - 2*m)) :
    2 ^ j * w P ≤ w (P - 2*m*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (fun i hi => hfast i (by omega))
    have h2 := hfast j (by omega)
    have e : P - 2*m*j - 2*m = P - 2*m*(j+1) := by
      rw [Nat.sub_sub, mul_add, mul_one]
    rw [e] at h2
    rw [pow_succ]; nlinarith

lemma h51_step (m L n₀ : ℕ) (c : ℝ) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hanti : Antitone w)
    (hL : 1 < 2 ^ L * c) (hn₀ : 2*m*(L+2) < n₀)
    (hslow : ∀ n, 4*m < n → w (n-2*m) ≤ 2*w n → c*w n ≤ w (2*(n-2*m)))
    (k : ℕ) (hk : n₀ ≤ k) (hks : w (k-2*m) ≤ 2*w k) :
    ∃ k', 2*k ≤ k' + 2*m*(L+2) ∧ c * w k ≤ w k' ∧ w (k'-2*m) ≤ 2*w k' := by
  have hk4 : 4*m < k := by nlinarith
  have hc := hslow k hk4 hks
  set P := 2*(k-2*m) with hP
  by_contra hcon
  push_neg at hcon
  have hfast : ∀ i, i < L → 2 * w (P - 2*m*i) < w (P - 2*m*i - 2*m) := by
    intro i hi
    have hle : P - 2*m*i ≤ P := Nat.sub_le _ _
    have h1 := hcon (P - 2*m*i) (by
      have : 2*m*i ≤ 2*m*L := Nat.mul_le_mul_left _ hi.le
      have : 2*m*(L+2) = 2*m*L + 4*m := by ring
      omega) (le_trans (hc) (hanti hle))
    linarith
  have hch := h51_fastchain m P L w hfast
  have hge : k ≤ P - 2*m*L := by
    have : 2*m*(L+2) = 2*m*L + 4*m := by ring
    omega
  have h3 := hanti hge
  have hwk := hw k
  have : 2 ^ L * (c * w k) ≤ 2 ^ L * w P := mul_le_mul_of_nonneg_left hc (by positivity)
  nlinarith

theorem solution (m : ℕ) (hm : 0 < m) (c q : ℝ)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ n₀ : ℕ, 4*m < n₀ ∧ ∀ w : ℕ → ℝ,
      (∀ n, 0 < w n) → Antitone w →
      (∃ D : ℝ, ∀ n, w n ≤ D*q^n) →
      (∀ n, 4*m < n → w (n-2*m) ≤ 2*w n → c*w n ≤ w (2*(n-2*m))) →
      ∀ n, n₀ ≤ n → 2*w n < w (n-2*m) := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / c) (by norm_num : (1:ℝ) < 2)
  have hL' : 1 < 2 ^ L * c := by
    rw [div_lt_iff₀ hc] at hL; linarith
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hc hq1
  set A := 2*m*(L+2) with hA
  refine ⟨A + 1 + N1, by
    have : 2*m*(L+2) = 2*m*L + 4*m := by ring
    omega, ?_⟩
  intro w hw hanti ⟨D, hD⟩ hslow n hn
  by_contra hns
  push_neg at hns
  -- chain
  have chain : ∀ i : ℕ, ∃ k, n + i * (1 + N1) ≤ k ∧ c ^ i * w n ≤ w k ∧ w (k-2*m) ≤ 2*w k := by
    intro i
    induction i with
    | zero => exact ⟨n, by simp, by simp, hns⟩
    | succ i ih =>
      obtain ⟨k, hk1, hk2, hk3⟩ := ih
      obtain ⟨k', h1, h2, h3⟩ := h51_step m L (A + 1 + N1) c w hw hanti hL' (by omega) hslow k
        (by nlinarith) hk3
      refine ⟨k', by
        have : n + (i+1) * (1 + N1) = n + i * (1+N1) + (1 + N1) := by ring
        omega, ?_, h3⟩
      rw [pow_succ]
      calc c ^ i * c * w n = c * (c ^ i * w n) := by ring
        _ ≤ c * w k := mul_le_mul_of_nonneg_left hk2 hc.le
        _ ≤ w k' := h2
  -- contradiction
  have hqs : q ^ (1 + N1) < c := by
    calc q ^ (1 + N1) ≤ q ^ N1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ < c := hN1
  set r := c / q ^ (1 + N1) with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (D / w n) hr1
  obtain ⟨k, hk1, hk2, -⟩ := chain i
  have hDk := hD k
  have hqk : q ^ k ≤ q ^ (i * (1 + N1)) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hwn := hw n
  have hDpos : 0 ≤ D := by
    have := hw 0; have := hD 0; simp at this; linarith
  have e1 : c ^ i = r ^ i * (q ^ (1+N1)) ^ i := by
    rw [hr, div_pow, div_mul_cancel₀]; positivity
  have e2 : (q ^ (1+N1)) ^ i = q ^ (i * (1+N1)) := by rw [← pow_mul, mul_comm]
  rw [div_lt_iff₀ hwn] at hi
  have hpos : 0 < q ^ (i * (1 + N1)) := by positivity
  have : r ^ i * w n * q ^ (i * (1 + N1)) ≤ D * q ^ (i * (1 + N1)) := by
    calc r ^ i * w n * q ^ (i * (1 + N1)) = c ^ i * w n := by rw [e1, e2]; ring
      _ ≤ w k := hk2
      _ ≤ D * q ^ k := hDk
      _ ≤ D * q ^ (i * (1 + N1)) := mul_le_mul_of_nonneg_left hqk hDpos
  have := le_of_mul_le_mul_right this hpos
  linarith

