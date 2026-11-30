-- Prove2me | solution 1 for Auto.aux_leftBumpOneLong_final_scalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:31.222311+00:00
-- url     : https://prove2.me/submissions/1ecd8dd1-0c19-4dcd-bde2-34f8f0eec171

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (k : ℤ) :
    let R : ℝ := (2 : ℝ) ^ (-k)
    let C : ℝ := C_thetaPrimitive 2
    let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
    4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n) =
      C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2) := by
  dsimp
  let R : ℝ := (2 : ℝ) ^ (-k)
  let C : ℝ := C_thetaPrimitive 2
  let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
  change 4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n) =
    C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hCpos : 0 < C := by
    dsimp [C]
    norm_num [C_thetaPrimitive, C_uniPair]
  have hcinv : c⁻¹ = 16 * C ^ 2 * Real.rpow R (-(1 / 2 : ℝ)) := by
    dsimp [c]
    rw [mul_inv_rev, ← Real.rpow_neg hRpos.le]
    field_simp [hCpos.ne']
  have hgamma : Real.rpow 2 ((k : ℝ) / 2) =
      Real.rpow ((2 : ℝ) ^ (-k)) (-(1 / 2 : ℝ)) := by
    calc
      Real.rpow 2 ((k : ℝ) / 2) =
          Real.rpow 2 ((((-k : ℤ) : ℝ) * (-(1 / 2 : ℝ)))) := by
        congr 1
        push_cast
        ring
      _ = Real.rpow ((2 : ℝ) ^ (-k)) (-(1 / 2 : ℝ)) := by
        simpa using (Real.rpow_intCast_mul (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
          (-k) (-(1 / 2 : ℝ)))
  rw [hcinv, ← hgamma]
  change 4 * (16 * C ^ 2 * Real.rpow 2 ((k : ℝ) / 2) *
      C_inductPositiveTermsReductionWhitney n) =
    ((2 : ℝ) ^ 6 * C_inductPositiveTermsReductionWhitney n * C ^ 2) *
      Real.rpow 2 ((k : ℝ) / 2)
  norm_num
  ring
end Auto
