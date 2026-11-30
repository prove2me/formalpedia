-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianBase_IPT_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:10.447677+00:00
-- url     : https://prove2.me/submissions/88e8ade0-1a68-470e-b102-952031d5771c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_d5.hex_c7.Thm_Auto_aux_inductPositiveTerms_gaussianBase_tensorSquareExtension_eq_sandwich

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {C C' : ℝ}
    (hC : 1 ≤ C')
    (hIPT : InductPositiveTerms n (k + 1) C' (by omega) (by omega) hC)
    (γ : GeometricParameters n) (hγ : γ.k = k)
    (i : Fin γ.k) (ι : MultiplierIndex γ)
    (w : aux_GaussianDominationWitness γ (by simpa [hγ] using hkn) i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) :
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j)) ≤
      ENNReal.ofReal
        (C' * Real.rpow
          (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) : ℝ)
          (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by
  have hseq :
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j)) =
      sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
        (aux_sMultiplierTensorSquare
          (aux_augmentedIncreaseParameters γ i ι w b hb m))
        (Fin.last γ.k) := by
    funext j
    exact gaussianBase_tensorSquareExtension_eq_sandwich γ i ι w b hb m j
  rw [hseq]
  let δ := aux_augmentedIncreaseParameters γ i ι w b hb m
  change kernelSequenceSeminorm n δ.k δ.one_le_k δ.k_le_n
      (sandwichKernel δ (aux_sMultiplierTensorSquare δ) (Fin.last γ.k)) ≤
    ENNReal.ofReal (C' * Real.rpow (geometricDelta δ : ℝ)
      (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)))
  have hδk : δ.k = k + 1 := by
    simp [δ, aux_augmentedIncreaseParameters, hγ]
  have hbound := hIPT δ hδk (Fin.last γ.k)
  have hexp : ((k + 1 : ℕ) : ℤ) - (n : ℤ) + 1 =
      (k : ℤ) - (n : ℤ) + 2 := by omega
  rw [hexp] at hbound
  exact hbound
end Auto.aux_inductPositiveTerms
