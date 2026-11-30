-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_one_le_of_cauchySchwarz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:40.510913+00:00
-- url     : https://prove2.me/submissions/91a6eb60-6162-4b4a-aec4-2db95d035815

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 < n)
    (L : KernelSequence 1) (T : KernelSequence 2)
    {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hT : kernelSequenceSeminorm n 2 (by omega) (by omega) T ≤ ENNReal.ofReal U)
    (hpoint : ∀ (J : {J : ℕ // 0 < J}) (F : NormalizedFunctionTuple n),
      |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, L (j : ℤ) y)
        (fun r => F.1 r)| ≤
      Real.sqrt |prismForm n 2 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, T (j : ℤ) y)
        (fun r => F.1 r)| * Real.sqrt (C * (J.1 : ℝ))) :
    kernelSequenceSeminorm n 1 (by omega) (by omega) L ≤
      ENNReal.ofReal (Real.sqrt C * Real.sqrt U) := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let a : ℝ := min 1 (Real.rpow (J.1 : ℝ)
    (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))
  let a' : ℝ := min 1 (Real.rpow (J.1 : ℝ)
    (-1 + (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)))
  let P : ℝ := |prismForm n 2 (by omega) (by omega)
    (fun y => ∑ j ∈ Finset.range J.1, T (j : ℤ) y)
    (fun r => F.1 r)|
  have hTterm : ENNReal.ofReal (a' * P) ≤
      kernelSequenceSeminorm n 2 (by omega) (by omega) T := by
    unfold kernelSequenceSeminorm
    apply le_iSup_of_le J
    apply le_iSup_of_le F
    simp [a', P]
  have hP : a' * P ≤ U := by
    apply (ENNReal.ofReal_le_ofReal_iff hU).mp
    exact hTterm.trans hT
  have hP0 : 0 ≤ P := abs_nonneg _
  have hS0 : 0 ≤ C * (J.1 : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hnormal : a ^ 2 * (J.1 : ℝ) = a' := by
    calc
      a ^ 2 * (J.1 : ℝ) = min 1 (Real.rpow (J.1 : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 2))) := by
        simpa [a] using aux_increaseDataDiagonal.aux_interior_normalizer_square
          (n := n) (k := 1) J.2 (by omega)
      _ = a' := by
        dsimp [a']
        congr 2
        ring_nf
  have hreal : a *
      |prismForm n 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, L (j : ℤ) y)
        (fun r => F.1 r)| ≤ Real.sqrt C * Real.sqrt U := by
    calc
      a * |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J.1, L (j : ℤ) y)
          (fun r => F.1 r)| ≤
          a * (Real.sqrt P * Real.sqrt (C * (J.1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hpoint J F) ha
      _ ≤ Real.sqrt C * Real.sqrt U :=
        aux_increaseDataDiagonal.aux_normalized_cauchy_real
          ha hP0 hS0 hC hU hnormal hP le_rfl
  simpa [a] using ENNReal.ofReal_le_ofReal hreal
end Auto
