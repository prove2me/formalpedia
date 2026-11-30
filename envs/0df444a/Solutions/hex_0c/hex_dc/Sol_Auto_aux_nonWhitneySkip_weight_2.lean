-- Prove2me | solution 2 for Auto.aux_nonWhitneySkip_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:13:02.287757+00:00
-- url     : https://prove2.me/submissions/c655a0d9-05e4-47fc-95c6-580b51cc11ef

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) :
    min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) =
      Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
        min 1 (Real.rpow ((2 * J : ℕ) : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) := by
  let alpha : ℝ := 1 - Real.rpow 2 (2 - (n : ℝ))
  have hpow : (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) =
      Real.rpow 2 (2 - (n : ℝ)) := by
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hexp : -1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) = -alpha := by
    rw [hpow]
    dsimp [alpha]
    ring
  rw [hexp]
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 2 - (n : ℝ) ≤ 0 := by linarith
  have hpower_le : Real.rpow 2 (2 - (n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hbase
  have halpha : 0 ≤ alpha := by
    change 0 ≤ 1 - Real.rpow 2 (2 - (n : ℝ))
    linarith
  have hJone : (1 : ℝ) ≤ J := by
    exact_mod_cast (Nat.succ_le_iff.mpr hJ)
  have htwoJpos : 0 < 2 * J := by omega
  have htwoJone : (1 : ℝ) ≤ (2 * J : ℕ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr htwoJpos)
  have hJpow : Real.rpow (J : ℝ) (-alpha) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hJone (by linarith)
  have htwoJpow : Real.rpow ((2 * J : ℕ) : ℝ) (-alpha) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos htwoJone (by linarith)
  rw [min_eq_right hJpow, min_eq_right htwoJpow]
  have hcast : ((2 * J : ℕ) : ℝ) = 2 * (J : ℝ) := by norm_num
  rw [hcast]
  change Real.rpow (J : ℝ) (-alpha) =
    Real.rpow 2 alpha * Real.rpow (2 * (J : ℝ)) (-alpha)
  have hmul : Real.rpow (2 * (J : ℝ)) (-alpha) =
      Real.rpow 2 (-alpha) * Real.rpow (J : ℝ) (-alpha) := by
    exact Real.mul_rpow (by norm_num) (by positivity)
  rw [hmul]
  change Real.rpow (J : ℝ) (-alpha) =
    Real.rpow 2 alpha *
      (Real.rpow 2 (-alpha) * Real.rpow (J : ℝ) (-alpha))
  have hcancel : Real.rpow 2 alpha * Real.rpow 2 (-alpha) = 1 := by
    have hadd : Real.rpow 2 (alpha + -alpha) =
        Real.rpow 2 alpha * Real.rpow 2 (-alpha) := by
      exact Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    rw [← hadd]
    norm_num
  calc
    Real.rpow (J : ℝ) (-alpha) = 1 * Real.rpow (J : ℝ) (-alpha) := by ring
    _ = (Real.rpow 2 alpha * Real.rpow 2 (-alpha)) *
        Real.rpow (J : ℝ) (-alpha) := by rw [hcancel]
    _ = Real.rpow 2 alpha *
        (Real.rpow 2 (-alpha) * Real.rpow (J : ℝ) (-alpha)) := by ring
end Auto
