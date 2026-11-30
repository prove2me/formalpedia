-- Prove2me | solution 1 for Auto.aux_sandwichMultiplierIndexPartialSum_sub_eq_sandwichKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:35.502115+00:00
-- url     : https://prove2.me/submissions/3a084a4a-7ec5-44a8-b470-487509e07a5a

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (X : DoubleSequence γ.k)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k)
    (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    sandwichMultiplierIndexPartialSum γ Xι i j N - sandwichKernel γ X i j =
      sandwichKernel γ (multiplierIndexPartialDifference γ X Xι N) i j := by
  classical
  funext y
  unfold sandwichMultiplierIndexPartialSum multiplierIndexPartialDifference
    multiplierIndexPartialSum sandwichKernel
  simp only [Pi.sub_apply, Finset.sum_apply]
  have hkernel_apply (ξ : ℤ × ℤ) :
      (if hξ : ξ ∈ multiplierIndexSet γ then
        (fun z : Auto.RealVector γ.k ×
            Auto.RealVector γ.k =>
          (∏ m ∈ Finset.univ.filter (fun m => m < i), gammaGaussian γ m j (z.1 m, z.2 m)) *
            Xι ⟨ξ, hξ⟩ i j (z.1 i, z.2 i) *
          (∏ m ∈ Finset.univ.filter (fun m => i < m),
            gammaGaussian γ m (j - 1) (z.1 m, z.2 m))) else
          (0 : Auto.MKernel γ.k)) y =
        if hξ : ξ ∈ multiplierIndexSet γ then
          (∏ m ∈ Finset.univ.filter (fun m => m < i), gammaGaussian γ m j (y.1 m, y.2 m)) *
            Xι ⟨ξ, hξ⟩ i j (y.1 i, y.2 i) *
          (∏ m ∈ Finset.univ.filter (fun m => i < m),
            gammaGaussian γ m (j - 1) (y.1 m, y.2 m)) else 0 := by
    split_ifs <;> rfl
  have hmiddle_apply (ξ : ℤ × ℤ) :
      (if hξ : ξ ∈ multiplierIndexSet γ then Xι ⟨ξ, hξ⟩ i j else 0) (y.1 i, y.2 i) =
        if hξ : ξ ∈ multiplierIndexSet γ then Xι ⟨ξ, hξ⟩ i j (y.1 i, y.2 i) else 0 := by
    split_ifs <;> rfl
  simp_rw [hkernel_apply, hmiddle_apply]
  let A : ℝ := ∏ m ∈ Finset.univ.filter (fun m => m < i),
    gammaGaussian γ m j (y.1 m, y.2 m)
  let B : ℝ := ∏ m ∈ Finset.univ.filter (fun m => i < m),
    gammaGaussian γ m (j - 1) (y.1 m, y.2 m)
  change (∑ ξ ∈ aux_multiplierIndexTruncation γ N,
      if hξ : ξ ∈ multiplierIndexSet γ then
        A * Xι ⟨ξ, hξ⟩ i j (y.1 i, y.2 i) * B else 0) -
      A * X i j (y.1 i, y.2 i) * B =
    A * ((∑ ξ ∈ aux_multiplierIndexTruncation γ N,
      if hξ : ξ ∈ multiplierIndexSet γ then Xι ⟨ξ, hξ⟩ i j (y.1 i, y.2 i) else 0) -
      X i j (y.1 i, y.2 i)) * B
  have hterm (ξ : ℤ × ℤ) :
      (if hξ : ξ ∈ multiplierIndexSet γ then
        A * Xι ⟨ξ, hξ⟩ i j (y.1 i, y.2 i) * B else 0) =
      A * (if hξ : ξ ∈ multiplierIndexSet γ then
        Xι ⟨ξ, hξ⟩ i j (y.1 i, y.2 i) else 0) * B := by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change A * _ * B - A * X i j (y.1 i, y.2 i) * B =
    A * (_ - X i j (y.1 i, y.2 i)) * B
  ring
end Auto
