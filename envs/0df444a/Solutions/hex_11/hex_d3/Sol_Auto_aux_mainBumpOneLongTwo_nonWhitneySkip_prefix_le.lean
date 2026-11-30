-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:05:15.213587+00:00
-- url     : https://prove2.me/submissions/dc9ee86c-65fd-4f01-ab2d-1bf39baea06d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_52.hex_a3.Thm_Auto_aux_shortLong_variationExponent_nonneg
public import Theorems.hex_36.hex_95.Thm_Auto_aux_mainBumpOneLongTwo_nonWhitneySkip_prefix

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (N J : ℕ) (hNJ : N ≤ J) :
    ∑ j : Fin N,
      eLpNorm
        (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  by_cases hN : N = 0
  · subst N
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hprefix := aux_mainBumpOneLongTwo_nonWhitneySkip_prefix hn a ha phi0 phi1 hpair f N hNpos
    have hpow : (N : ℝ) ^ variationExponent n ≤ (J : ℝ) ^ variationExponent n :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hNJ)
        (aux_shortLong_variationExponent_nonneg hn)
    have hpowENN : ENNReal.ofReal ((N : ℝ) ^ variationExponent n) ≤
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := ENNReal.ofReal_le_ofReal hpow
    exact hprefix.trans (mul_le_mul_of_nonneg_left hpowENN bot_le)
end Auto
