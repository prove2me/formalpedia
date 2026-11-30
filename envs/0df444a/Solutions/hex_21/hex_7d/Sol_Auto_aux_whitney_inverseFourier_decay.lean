-- Prove2me | solution 1 for Auto.aux_whitney_inverseFourier_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:15:38.574578+00:00
-- url     : https://prove2.me/submissions/454f732c-c1df-48d4-b98a-da145c532186

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_02.hex_59.Thm_Auto_aux_inv_two_pi_lt_sixth
public import Theorems.hex_8b.hex_5b.Thm_Auto_smoothDecay2


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (q : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hqCont : ContDiff ℝ 2 q)
    (hqSupp : tsupport q ⊆ Set.Icc (-((2 : ℝ) ^ 6)) ((2 : ℝ) ^ 6))
    (hzero : ∀ xi : ℝ, ‖q xi‖ ≤ C)
    (hderiv : ∀ xi : ℝ, ‖iteratedDeriv 2 q xi‖ ≤ C) (x : ℝ) :
    ‖FourierTransformInv.fourierInv q x‖ ≤
      (2 : ℝ) ^ 9 * C * bracketBump x ^ 2 := by
  have hcompact : HasCompactSupport q :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hqSupp
  have hraw := (smoothDecay2 2 (by norm_num) q hqCont hcompact).2 x
  let A : ℝ := sSup (Set.range fun xi : ℝ => ‖q xi‖)
  let D : ℝ := sSup (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖)
  let S : ℝ := ((2 * Real.pi)⁻¹ : ℝ) ^ 2
  let V : ℝ := (volume (tsupport q)).toReal
  have hAbdd : BddAbove (Set.range fun xi : ℝ => ‖q xi‖) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨xi, rfl⟩
    exact hzero xi
  have hDbdd : BddAbove (Set.range fun xi : ℝ => ‖iteratedDeriv 2 q xi‖) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨xi, rfl⟩
    exact hderiv xi
  have hA : A ≤ C := by
    dsimp [A]
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    exact hzero xi
  have hD : D ≤ C := by
    dsimp [D]
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    exact hderiv xi
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact (norm_nonneg (q 0)).trans (le_csSup hAbdd ⟨0, rfl⟩)
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact (norm_nonneg (iteratedDeriv 2 q 0)).trans (le_csSup hDbdd ⟨0, rfl⟩)
  have hS : S ≤ 1 := by
    dsimp [S]
    have hbase : (2 * Real.pi)⁻¹ ≤ 1 := by
      exact (le_of_lt aux_inv_two_pi_lt_sixth).trans (by norm_num)
    exact pow_le_one₀ (by positivity) hbase
  have hSD : S * D ≤ C := by
    calc
      S * D ≤ 1 * D := mul_le_mul_of_nonneg_right hS hD0
      _ = D := one_mul _
      _ ≤ C := hD
  have hmax : max A (S * D) ≤ C := max_le hA hSD
  have hmeasure : volume (tsupport q) ≤
      volume (Set.Icc (-((2 : ℝ) ^ 6)) ((2 : ℝ) ^ 6)) :=
    MeasureTheory.measure_mono hqSupp
  have hfinite : volume (Set.Icc (-((2 : ℝ) ^ 6)) ((2 : ℝ) ^ 6)) ≠ ∞ := by
    rw [Real.volume_Icc]
    norm_num
  have hV : V ≤ (2 : ℝ) ^ 7 := by
    dsimp [V]
    calc
      (volume (tsupport q)).toReal ≤
          (volume (Set.Icc (-((2 : ℝ) ^ 6)) ((2 : ℝ) ^ 6))).toReal :=
        ENNReal.toReal_mono hfinite hmeasure
      _ = (2 : ℝ) ^ 7 := by
        rw [Real.volume_Icc]
        norm_num
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hmax0 : 0 ≤ max A (S * D) := hA0.trans (le_max_left _ _)
  have hbr : 0 ≤ bracketBump x ^ 2 := by positivity
  have hcsmooth : 0 ≤ C_smoothDecay2 2 := by norm_num [C_smoothDecay2]
  change ‖FourierTransformInv.fourierInv q x‖ ≤
    C_smoothDecay2 2 * max A (S * D) * V * bracketBump x ^ 2 at hraw
  calc
    ‖FourierTransformInv.fourierInv q x‖ ≤
        C_smoothDecay2 2 * max A (S * D) * V * bracketBump x ^ 2 := hraw
    _ ≤ C_smoothDecay2 2 * C * V * bracketBump x ^ 2 := by gcongr
    _ ≤ C_smoothDecay2 2 * C * ((2 : ℝ) ^ 7) * bracketBump x ^ 2 := by gcongr
    _ = (2 : ℝ) ^ 9 * C * bracketBump x ^ 2 := by
      congr 1
      norm_num [C_smoothDecay2]
      ring
end Auto
