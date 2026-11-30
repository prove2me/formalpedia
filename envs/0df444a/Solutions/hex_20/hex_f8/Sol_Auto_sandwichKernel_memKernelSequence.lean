-- Prove2me | solution 1 for Auto.sandwichKernel_memKernelSequence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:11:56.52356+00:00
-- url     : https://prove2.me/submissions/f8828625-2845-4da6-bf7c-f373ed8a9160

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_02.hex_e0.Thm_Auto_aux_sandwich_factor
public import Theorems.hex_eb.hex_7d.Thm_Auto_aux_fintype_plane_product_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (hX : MemDoubleSequence γ.k X) (i : Fin γ.k) :
    MemKernelSequence γ.k (sandwichKernel γ X i) := by
  intro j
  let A : Fin γ.k → RealPlane → ℝ := fun m =>
    if m < i then gammaGaussian γ m j else
      if i < m then gammaGaussian γ m (j - 1) else X i j
  have hA (m : Fin γ.k) : MemW0 (A m) := by
    by_cases hmi : m < i
    · simpa [A, hmi] using aux_gammaGaussian_memW0 γ m j
    by_cases him : i < m
    · simpa [A, hmi, him] using aux_gammaGaussian_memW0 γ m (j - 1)
    have hm : m = i := by omega
    subst m
    simpa [A] using hX i j
  have hprod : MemW0 (fun y : RealVector γ.k × RealVector γ.k =>
      ∏ m, A m (y.1 m, y.2 m)) :=
    aux_fintype_plane_product_memW0 γ.k A hA
  convert hprod using 1
  funext y
  let a : Fin γ.k → ℝ := fun m => gammaGaussian γ m j (y.1 m, y.2 m)
  let b : Fin γ.k → ℝ := fun m => gammaGaussian γ m (j - 1) (y.1 m, y.2 m)
  let c : Fin γ.k → ℝ := fun m => X i j (y.1 m, y.2 m)
  dsimp only [sandwichKernel, A, a, b, c]
  simp only [ite_apply]
  change (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
      ∏ m ∈ Finset.univ.filter (fun m => i < m), b m =
    ∏ m, if m < i then a m else if i < m then b m else c m
  exact (aux_sandwich_factor i a b c).symm
end Auto
