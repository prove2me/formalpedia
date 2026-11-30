-- Prove2me | solution 1 for Auto.aux_hMultiplier_seminorm_le_symmetricLMultiplierSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:06.936601+00:00
-- url     : https://prove2.me/submissions/10bf73df-3409-4986-aa54-04479772433f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_73.hex_8d.Thm_Auto_aux_finiteSandwichLMultiplier_convergesL1
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_53.hex_3e.Thm_Auto_lMultiplier_memDoubleSequence
public import Theorems.hex_70.hex_27.Thm_Auto_prismSumLeSumPrismL1
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (hMultiplier γ) i) ≤
      sumOverMultiplierIndexENNReal γ (fun ι =>
        kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (sandwichKernel γ (lMultiplier γ ι) i)) := by
  classical
  unfold kernelSequenceSeminorm sumOverMultiplierIndexENNReal
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let M : MKernel γ.k := fun y => ∑ j ∈ Finset.range J.1,
    sandwichKernel γ (hMultiplier γ) i (j : ℤ) y
  let Mι : MultiplierIndex γ → MKernel γ.k := fun ι y =>
    ∑ j ∈ Finset.range J.1, sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y
  have hM : MemW0 M := by
    dsimp [M]
    apply aux_memW0_finset_sum
    intro j hj
    exact sandwichKernel_memKernelSequence γ (hMultiplier γ)
      (hMultiplier_memDoubleSequence γ) i (j : ℤ)
  have hMι (ι : MultiplierIndex γ) : MemW0 (Mι ι) := by
    dsimp [Mι]
    apply aux_memW0_finset_sum
    intro j hj
    exact sandwichKernel_memKernelSequence γ (lMultiplier γ ι)
      (lMultiplier_memDoubleSequence γ ι) i (j : ℤ)
  have hconverges : Tendsto (fun N : ℕ => eLpNorm
      (mKernelMultiplierIndexPartialSum γ Mι N - M) 1 volume) atTop (nhds 0) := by
    simpa [M, Mι] using aux_finiteSandwichLMultiplier_convergesL1 γ i J.1
  have hprism := prismSumLeSumPrismL1 γ M Mι hM hMι hconverges F.1 F.2
  let w : ℝ := min 1
    (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 1)))
  have hw : 0 ≤ w := by
    dsimp [w]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let P : ℝ := prismForm n γ.k γ.one_le_k γ.k_le_n M (fun a => F.1 a)
  have hprism' : ENNReal.ofReal |P| ≤
      ⨆ N, prismMultiplierIndexPartialAbsoluteSum γ Mι F.1 N := by
    simpa [P, Real.enorm_eq_ofReal_abs] using hprism
  change ENNReal.ofReal (w * |P|) ≤ _
  calc
    ENNReal.ofReal (w * |P|) = ENNReal.ofReal w * ENNReal.ofReal |P| :=
      ENNReal.ofReal_mul hw
    _ ≤ ENNReal.ofReal w * (⨆ N,
        prismMultiplierIndexPartialAbsoluteSum γ Mι F.1 N) := by gcongr
    _ = ⨆ N, ENNReal.ofReal w * prismMultiplierIndexPartialAbsoluteSum γ Mι F.1 N :=
      ENNReal.mul_iSup _ _
    _ ≤ _ := by
      refine iSup_le fun N => ?_
      apply le_iSup_of_le N
      unfold prismMultiplierIndexPartialAbsoluteSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro ξ hξ
      split_ifs with hξmem
      · change ENNReal.ofReal w *
            ‖prismForm n γ.k γ.one_le_k γ.k_le_n (Mι ⟨ξ, hξmem⟩)
              (fun a => F.1 a)‖ₑ ≤
            kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
              (sandwichKernel γ (lMultiplier γ ⟨ξ, hξmem⟩) i)
        have hterm : ENNReal.ofReal (w *
            |prismForm n γ.k γ.one_le_k γ.k_le_n (Mι ⟨ξ, hξmem⟩)
              (fun a => F.1 a)|) ≤
            kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
              (sandwichKernel γ (lMultiplier γ ⟨ξ, hξmem⟩) i) := by
          unfold kernelSequenceSeminorm
          apply le_iSup_of_le J
          apply le_iSup_of_le F
          simp [w, Mι]
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hw]
        exact hterm
      · simp
end Auto
