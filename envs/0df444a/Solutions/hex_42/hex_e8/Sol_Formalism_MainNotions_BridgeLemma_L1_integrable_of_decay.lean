-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.integrable_of_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:49:56.410034+00:00
-- url     : https://prove2.me/submissions/5e7eb676-7d43-47da-a6bb-077fb9980e25

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_c8.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_L1_volGrowthR
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_19.hex_cc.Thm_Formalism_REAL_ball_finite_measure_holds
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_d0.hex_2b.Thm_Formalism_REAL_continuous_hs_real_place_taylor
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open Formalism.MainNotions.BridgeLemma.L1
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma.L1
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (s : Bool) (f : UJ ε → ℂ) (hf : Continuous f)
    (h1 : ∀ g, ‖f g‖ ≤ 1) (a : ℝ) (ha : ((2 * (n * Fintype.card (SgIx ε s)) : ℕ) : ℝ) < a)
    (hdec : ∀ g, (n : ℝ) * Real.exp 2 + 1 < hsG g →
      ∃ t : ℝ, hsG g ≤ n * Real.exp (2 * t) ∧ ‖f g‖ ≤ Real.exp (-(a * t))) :
    Integrable f (muG ε) := by
  obtain ⟨C, hC0, hC⟩ := volGrowthR ε s
  set N : ℕ := 2 * (n * Fintype.card (SgIx ε s)) with hN
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg N) ha
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A0 : ℝ := Real.exp (a * Real.log n / 2)
  let y : ℝ := Real.exp (-(a * Real.log 2))
  let r : ℝ := 2 ^ N * y
  have hy0 : 0 < y := Real.exp_pos _
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have e : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    show 2 ^ N * Real.exp (-(a * Real.log 2)) < 1
    rw [e, ← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith
  let B0 : Set (UJ ε) := {g | hsG g ≤ (n : ℝ) * Real.exp 2 + 1}
  let S : ℕ → Set (UJ ε) := fun j => {g | hsG g ≤ ((2 : ℝ) ^ j) ^ 2}
  have hcont : Continuous (hsG : UJ ε → ℝ) := continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε)
  have hB0m : MeasurableSet B0 := (isClosed_le hcont continuous_const).measurableSet
  have hSm : ∀ j, MeasurableSet (S j) := fun j => (isClosed_le hcont continuous_const).measurableSet
  let c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (A0 * y ^ j)
  let F : UJ ε → ℝ≥0∞ := fun g => B0.indicator (fun _ => 1) g + ∑' j, (S (j + 1)).indicator (fun _ => c j) g
  have hpt : ∀ g, ‖f g‖ₑ ≤ F g := by
    intro g
    by_cases hg : g ∈ B0
    · calc ‖f g‖ₑ ≤ 1 := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_one.2 (h1 g)
        _ = B0.indicator (fun _ => (1 : ℝ≥0∞)) g := (Set.indicator_of_mem hg (fun _ => (1 : ℝ≥0∞))).symm
        _ ≤ F g := le_self_add
    · have hg' : (n : ℝ) * Real.exp 2 + 1 < hsG g := not_le.1 hg
      obtain ⟨t, ht1, ht2⟩ := hdec g hg'
      have hpos : (1 : ℝ) ≤ hsG g := by
        have : 0 ≤ (n : ℝ) * Real.exp 2 := by positivity
        linarith
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hpos (show (1 : ℝ) < 4 by norm_num)
      have hn0 : (0 : ℝ) < n := by
        by_contra hcon
        have : (n : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg n)
        rw [this, zero_mul] at ht1
        linarith
      have hmem : g ∈ S (j + 1) := by
        show hsG g ≤ ((2 : ℝ) ^ (j + 1)) ^ 2
        have : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 ^ (j + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]; exact hj2.le
      have hlog : (j : ℝ) * Real.log 2 - Real.log n / 2 ≤ t := by
        have h4 : (4 : ℝ) ^ j ≤ n * Real.exp (2 * t) := hj1.trans ht1
        have h5 := Real.log_le_log (by positivity) h4
        rw [Real.log_pow, Real.log_mul hn0.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
        have h6 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [h6] at h5
        linarith
      have hb : ‖f g‖ ≤ A0 * y ^ j := by
        refine ht2.trans ?_
        show Real.exp (-(a * t)) ≤ Real.exp (a * Real.log n / 2) * Real.exp (-(a * Real.log 2)) ^ j
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
      calc ‖f g‖ₑ ≤ c j := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hb
        _ = (S (j + 1)).indicator (fun _ => c j) g := (Set.indicator_of_mem hmem (fun _ => c j)).symm
        _ ≤ ∑' j, (S (j + 1)).indicator (fun _ => c j) g :=
            ENNReal.le_tsum (f := fun j => (S (j + 1)).indicator (fun _ => c j) g) j
        _ ≤ F g := le_add_self
  have hterm : ∀ j, c j * muG ε (S (j + 1)) ≤ ENNReal.ofReal (A0 * C * 2 ^ N * r ^ j) := by
    intro j
    have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    calc c j * muG ε (S (j + 1)) ≤ c j * ENNReal.ofReal (C * (2 ^ (j + 1)) ^ N) := by
          gcongr
          exact hC _ h2
      _ = ENNReal.ofReal (A0 * y ^ j * (C * (2 ^ (j + 1)) ^ N)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (A0 * C * 2 ^ N * r ^ j) := by
          congr 1
          show A0 * y ^ j * (C * (2 ^ (j + 1)) ^ N) = A0 * C * 2 ^ N * (2 ^ N * y) ^ j
          rw [mul_pow]
          ring
  have hFint : ∫⁻ g, F g ∂(muG ε) < ⊤ := by
    have e1 : ∫⁻ g, F g ∂(muG ε) = muG ε B0 + ∑' j, c j * muG ε (S (j + 1)) := by
      show ∫⁻ g, (B0.indicator (fun _ => 1) g + ∑' j, (S (j + 1)).indicator (fun _ => c j) g) ∂(muG ε) = _
      rw [lintegral_add_left (measurable_const.indicator hB0m), lintegral_indicator_const hB0m, one_mul,
        lintegral_tsum (fun j => (measurable_const.indicator (hSm (j + 1))).aemeasurable)]
      congr 1
      exact tsum_congr fun j => lintegral_indicator_const (hSm (j + 1)) _
    rw [e1]
    refine ENNReal.add_lt_top.2 ⟨ball_finite_measure_holds n ε _, ?_⟩
    have hsum : Summable fun j : ℕ => A0 * C * 2 ^ N * r ^ j :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    calc ∑' j, c j * muG ε (S (j + 1)) ≤ ∑' j, ENNReal.ofReal (A0 * C * 2 ^ N * r ^ j) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' j, A0 * C * 2 ^ N * r ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hf.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono hpt) hFint⟩
end Formalism.MainNotions.BridgeLemma.L1
