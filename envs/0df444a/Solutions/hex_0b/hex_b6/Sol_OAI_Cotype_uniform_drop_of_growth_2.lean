-- Prove2me | solution 2 for OAI.Cotype.uniform_drop_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-20T00:24:47.67408+00:00
-- url     : https://prove2.me/submissions/b1e86baf-b8f1-4808-8cc7-0b6547385f48

-- Generated from openai/math@1581d4c lean/OAI/Analysis/Cotype/SlowDrop.lean:L50-L95
-- (upload_full_project.md Phase 4): solution for node OAI.Cotype.uniform_drop_of_growth. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.Analysis.Cotype.SlowDrop ----
namespace OAI

noncomputable section
namespace Cotype

theorem exists_slow_block (w : ℕ → ℝ) (m K a n : ℕ) (c : ℝ)
    (hanti : Antitone w) (hpos : 0 < w n) (han : n ≤ a)
    (hK : 1 < (2 : ℝ)^K * c) (hend : c*w n ≤ w (a+2*m*K)) :
    ∃ j < K, w (a+2*m*j) ≤ 2*w (a+2*m*(j+1)) := by
  by_contra h
  push Not at h
  have hb : ∀ l ≤ K, (2 : ℝ)^l * w (a+2*m*l) ≤ w a := by
    intro l
    induction l with
    | zero => intro hl; simp
    | succ l ih =>
      intro hl
      have hs := le_of_lt (h l (by omega))
      calc
        (2 : ℝ)^(l+1) * w (a+2*m*(l+1)) =
            (2 : ℝ)^l * (2*w (a+2*m*(l+1))) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ)^l * w (a+2*m*l) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ w a := ih (by omega)
  have hlow := mul_le_mul_of_nonneg_left hend (show 0 ≤ (2 : ℝ)^K by positivity)
  have hstrict := mul_lt_mul_of_pos_right hK hpos
  have hupper := (hb K le_rfl).trans (hanti han)
  nlinarith

theorem next_slow_point (w : ℕ → ℝ) (m K L n : ℕ) (c : ℝ)
    (_hm : 0 < m) (hanti : Antitone w) (hpos : 0 < w n)
    (hK : 1 < (2 : ℝ)^K * c) (hn : L+2*m*K+4*m ≤ n)
    (hgrowth : c*w n ≤ w (2*(n-2*m))) :
    ∃ t, n+L ≤ t ∧ t ≤ 2*(n-2*m) ∧ w (t-2*m) ≤ 2*w t ∧ c*w n ≤ w t := by
  have he : n+L+2*m*K ≤ 2*(n-2*m) := by omega
  have hend : c*w n ≤ w (n+L+2*m*K) := hgrowth.trans (hanti he)
  obtain ⟨j,hj,hslow⟩ := exists_slow_block w m K (n+L) n c hanti hpos (by omega) hK hend
  let t := n+L+2*m*(j+1)
  have hte : t ≤ n+L+2*m*K := by dsimp [t]; nlinarith
  refine ⟨t,by dsimp [t]; omega,hte.trans he,?_,hend.trans (hanti hte)⟩
  have ht : t-2*m = n+L+2*m*j := by dsimp [t]; simp only [Nat.mul_add, Nat.mul_one]; omega
  rw [ht]
  exact hslow

theorem uniform_drop_of_growth (m : ℕ) (hm : 0 < m) (c q : ℝ)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ n₀ : ℕ, 4*m < n₀ ∧ ∀ w : ℕ → ℝ,
      (∀ n, 0 < w n) → Antitone w →
      (∃ D : ℝ, ∀ n, w n ≤ D*q^n) →
      (∀ n, 4*m < n → w (n-2*m) ≤ 2*w n → c*w n ≤ w (2*(n-2*m))) →
      ∀ n, n₀ ≤ n → 2*w n < w (n-2*m) := by
  obtain ⟨K,hK0⟩ := exists_nat_gt (1/c)
  have hpow : (K : ℝ) < (2 : ℝ)^K := by exact_mod_cast Nat.lt_two_pow_self
  have hK : 1 < (2 : ℝ)^K*c := (div_lt_iff₀ hc).mp (hK0.trans hpow)
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (show 0 < c/2 by positivity) hq1
  let n₀ := L+2*m*K+4*m+1
  refine ⟨n₀,by dsimp [n₀]; omega,?_⟩
  intro w hw hanti hbound hgrowth n hn
  by_contra hdrop
  have hslow : w (n-2*m) ≤ 2*w n := le_of_not_gt hdrop
  let S : Set ℝ := {z | ∃ i, n₀ ≤ i ∧ w (i-2*m) ≤ 2*w i ∧ z = w i/q^i}
  have hne : S.Nonempty := ⟨w n/q^n,n,hn,hslow,rfl⟩
  obtain ⟨D,hD⟩ := hbound
  have hbd : BddAbove S := by
    refine ⟨D,?_⟩
    rintro z ⟨i,hi,hs,rfl⟩
    exact (div_le_iff₀ (pow_pos hq0 i)).mpr (hD i)
  have hsup : 0 < sSup S := (div_pos (hw n) (pow_pos hq0 n)).trans_le
    (le_csSup hbd ⟨n,hn,hslow,rfl⟩)
  obtain ⟨z,hz,hzgt⟩ := exists_lt_of_lt_csSup hne (show sSup S/2 < sSup S by linarith)
  obtain ⟨i,hi,hs,rfl⟩ := hz
  have hin : L+2*m*K+4*m ≤ i := by dsimp [n₀] at hi; omega
  have hi4 : 4*m < i := by dsimp [n₀] at hi; omega
  obtain ⟨t,htgap,htupper,htslow,htval⟩ := next_slow_point w m K L i c hm hanti (hw i) hK hin
    (hgrowth i hi4 hs)
  have hqt : q^t ≤ (c/2)*q^i := by
    calc
      _ ≤ q^(i+L) := pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) htgap
      _ = q^L*q^i := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hL) (le_of_lt (pow_pos hq0 i))
  have hratio : 2*(w i/q^i) ≤ w t/q^t := by
    apply (le_div_iff₀ (pow_pos hq0 t)).mpr
    calc
      _ ≤ (2*(w i/q^i))*((c/2)*q^i) :=
        mul_le_mul_of_nonneg_left hqt
          (mul_nonneg (by norm_num) (le_of_lt (div_pos (hw i) (pow_pos hq0 i))))
      _ = c*w i := by field_simp [ne_of_gt hq0]
      _ ≤ w t := htval
  have hts : w t/q^t ≤ sSup S := le_csSup hbd ⟨t,by omega,htslow,rfl⟩
  linarith

end Cotype

end

end OAI

-- ---- platform node ----
open OAI OAI.Cotype


theorem solution : type_of% @_root_.OAI.Cotype.uniform_drop_of_growth := @_root_.OAI.Cotype.uniform_drop_of_growth
