-- Prove2me | solution 1 for Auto.aux_augmentedLast_sandwich_eq_tensorSquareExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:45.442509+00:00
-- url     : https://prove2.me/submissions/84f745b6-eae7-4f5c-b033-16be395c1d82

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_5d.hex_29.Thm_Auto_aux_sigmaMultiplier_eq_sigmaScale
public import Theorems.hex_33.hex_23.Thm_Auto_aux_sqrt_sigmaScalePair
public import Theorems.hex_1b.hex_88.Thm_Auto_aux_augmentedIncreaseParameters_gammaGaussian_castSucc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
      (aux_sMultiplierTensorSquare (aux_augmentedIncreaseParameters γ i ι w b hb m))
      (Fin.last γ.k) j =
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (aux_augmentedLastBaseKernel γ i ι w b m j)
      (sigmaMultiplier γ ι i j) := by
  classical
  funext y
  let δ := aux_augmentedIncreaseParameters γ i ι w b hb m
  have hprod :
      (∏ r ∈ Finset.univ.filter (fun r : Fin (γ.k + 1) => r < Fin.last γ.k),
        gammaGaussian δ r j (y.1 r, y.2 r)) =
      aux_augmentedLastBaseKernel γ i ι w b m j
        (fun q => y.1 q.castSucc, fun q => y.2 q.castSucc) := by
    unfold aux_augmentedLastBaseKernel
    symm
    apply Finset.prod_bij (fun q _ => q.castSucc)
    · intro q _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last q⟩
    · intro q₁ _ q₂ _ hq
      exact Fin.castSucc_injective _ hq
    · intro r hr
      have hrlt : r < Fin.last γ.k := (Finset.mem_filter.mp hr).2
      have hrne : r ≠ Fin.last γ.k := ne_of_lt hrlt
      refine ⟨r.castPred hrne, Finset.mem_univ _, ?_⟩
      exact Fin.castSucc_castPred r hrne
    · intro q _
      simpa [δ] using
        (aux_augmentedIncreaseParameters_gammaGaussian_castSucc γ i ι w b hb m q j
          (y.1 q.castSucc, y.2 q.castSucc)).symm
  have hlast :
      aux_sMultiplierTensorSquare δ (Fin.last γ.k) j =
        tensorSquare (sigmaMultiplier γ ι i j) := by
    have horientation : δ.orientation (Fin.last γ.k) = 0 := by
      simp [δ, aux_augmentedIncreaseParameters, aux_augmentedIncreaseOrientation]
    have hscales : δ.scales (Fin.last γ.k) = aux_sigmaScalePair γ ι i := by
      simp [δ, aux_augmentedIncreaseParameters, aux_augmentedIncreaseScales]
    have hsigma : sMultiplier δ (Fin.last γ.k) j = sigmaMultiplier γ ι i j := by
      rw [aux_sigmaMultiplier_eq_sigmaScale]
      funext x
      unfold sMultiplier
      rw [dif_pos horientation]
      unfold squareRootGaussianDifference
      simp_rw [hscales]
      simp_rw [aux_sqrt_sigmaScalePair]
    funext v
    unfold aux_sMultiplierTensorSquare tensorSquare
    rw [hsigma]
  have herase (x : RealVector (γ.k + 1)) :
      aux_eraseVector (γ.k + 1) (by omega) (Fin.last γ.k) x =
        fun q => x q.castSucc := by
    funext q
    simp [aux_eraseVector]
  change sandwichKernel δ (aux_sMultiplierTensorSquare δ) (Fin.last γ.k) j y = _
  unfold sandwichKernel
  change
    (∏ r ∈ Finset.univ.filter (fun r : Fin (γ.k + 1) => r < Fin.last γ.k),
        gammaGaussian δ r j (y.1 r, y.2 r)) *
      aux_sMultiplierTensorSquare δ (Fin.last γ.k) j
        (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k)) *
      (∏ r ∈ Finset.univ.filter (fun r : Fin (γ.k + 1) => Fin.last γ.k < r),
        gammaGaussian δ r (j - 1) (y.1 r, y.2 r)) =
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (aux_augmentedLastBaseKernel γ i ι w b m j)
      (sigmaMultiplier γ ι i j) y
  have hright :
      (∏ r ∈ Finset.univ.filter (fun r : Fin (γ.k + 1) => Fin.last γ.k < r),
        gammaGaussian δ r (j - 1) (y.1 r, y.2 r)) = 1 := by
    rw [Finset.filter_false_of_mem]
    · simp
    · intro r _ hr
      exact not_lt_of_ge (Fin.le_last r) hr
  rw [hprod, hlast, hright]
  unfold tensorSquareExtension
  simp only [herase, mul_one]
  rfl
end Auto
