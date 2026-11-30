-- Prove2me | solution 1 for Auto.seminorm_diagonalBand_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:56:55.482566+00:00
-- url     : https://prove2.me/submissions/a11a79aa-9465-4528-96de-65fd4eeccb6f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_f8.hex_45.Thm_Auto_lift_reductionN_memW0
public import Theorems.hex_86.hex_f8.Thm_Auto_cauchySchwarzLift_reduction_eq
public import Theorems.hex_59.hex_c7.Thm_Auto_doublyCauchySchwarzKernel_diagonalBand_eq
public import Theorems.hex_a1.hex_03.Thm_Auto_cauchySchwarzAtNMinusOne_bound
public import Theorems.hex_81.hex_04.Thm_Auto_increaseDataReduction
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ) :
    kernelSequenceSeminorm 2 1 (by omega) (by omega)
      (aux_diagonalBandSequence D h) ≤
      ENNReal.ofReal (C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4)) := by
  classical
  let T : KernelSequence 2 := fun j => reductionMajorantKernel 2 D h j
  let U : ℝ := C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4)
  have hU : 0 ≤ U := by
    dsimp [U]
    exact mul_nonneg CincreaseDataReduction_nonneg (Real.rpow_nonneg (by norm_num) _)
  have hT : kernelSequenceSeminorm 2 2 (by omega) (by omega) T ≤ ENNReal.ofReal U := by
    simpa [T, U] using increaseDataReduction (n := 2) (by omega) D h
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let rho : Fin J.1 → MKernel 1 := fun l =>
    aux_liftPlaneKernel (reductionNKernel 2 D h (l.1 : ℤ))
  let phi : Fin J.1 → ℝ → ℝ := fun l => reductionSigma D h (l.1 : ℤ)
  have hrho (l : Fin J.1) : MemW0 (rho l) := by
    dsimp [rho]
    exact lift_reductionN_memW0 (by omega) D h (l.1 : ℤ)
  have hphi (l : Fin J.1) : MemW0 (phi l) := by
    dsimp [phi, reductionSigma]
    exact squareRootGaussianDifference_memW0
      (smul_mem_A D.a_spaced (by positivity)) (l.1 : ℤ)
  have hkernel :
      (fun y => ∑ j ∈ Finset.range J.1, aux_diagonalBandSequence D h (j : ℤ) y) =
        doublyCauchySchwarzKernel rho phi (0 : Fin 1) := by
    simpa [rho, phi] using doublyCauchySchwarzKernel_diagonalBand_eq D h J.1
  have hlift :
      (fun y => ∑ j ∈ Finset.range J.1, T (j : ℤ) y) =
        cauchySchwarzLift rho phi := by
    simpa [T, rho, phi] using cauchySchwarzLift_reduction_eq (n := 2) D h J.1
  have hnormal : min 1 (Real.rpow (J.1 : ℝ)
      (-1 + (2 : ℝ) ^ (((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + 1))) = 1 := by
    norm_num
  have hnormalTop : min 1 (Real.rpow (J.1 : ℝ)
      (-1 + (2 : ℝ) ^ (((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + 1))) = 1 := by
    norm_num
    exact_mod_cast (show 1 ≤ J.1 by omega)
  have hsup : sSup (Set.range (fun G : NormalizedFunctionTuple 2 =>
      |prismForm 2 2 (by omega) le_rfl
        (cauchySchwarzLift rho phi) (fun a x => G.1 a x)|)) ≤ U := by
    apply csSup_le
    · exact ⟨_, ⟨F, rfl⟩⟩
    rintro _ ⟨G, rfl⟩
    apply (ENNReal.ofReal_le_ofReal_iff hU).mp
    have hterm : ENNReal.ofReal
        |prismForm 2 2 (by omega) (by omega)
          (cauchySchwarzLift rho phi) (fun a x => G.1 a x)| ≤
        kernelSequenceSeminorm 2 2 (by omega) (by omega) T := by
      unfold kernelSequenceSeminorm
      apply le_iSup_of_le J
      apply le_iSup_of_le G
      rw [hnormalTop, one_mul, hlift]
    exact hterm.trans hT
  have hCS := cauchySchwarzAtNMinusOne_bound 1 J.1 (by omega) (by omega)
    rho phi hrho hphi (0 : Fin 1) F.1 F.2
  have hreal :
      |prismForm 2 1 (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1, aux_diagonalBandSequence D h (j : ℤ) y)
        (fun r => F.1 r)| ≤ U := by
    calc
      |prismForm 2 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J.1, aux_diagonalBandSequence D h (j : ℤ) y)
          (fun r => F.1 r)| =
          |prismForm 2 1 (by omega) (by omega)
            (doublyCauchySchwarzKernel rho phi (0 : Fin 1)) (fun r => F.1 r)| := by
            rw [hkernel]
      _ ≤ sSup (Set.range (fun G : NormalizedFunctionTuple 2 =>
          |prismForm 2 2 (by omega) le_rfl
            (cauchySchwarzLift rho phi) (fun a x => G.1 a x)|)) := hCS
      _ ≤ U := hsup
  simpa [hnormal, U] using ENNReal.ofReal_le_ofReal hreal
end Auto
