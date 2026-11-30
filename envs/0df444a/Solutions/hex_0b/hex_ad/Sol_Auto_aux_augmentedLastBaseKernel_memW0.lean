-- Prove2me | solution 1 for Auto.aux_augmentedLastBaseKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:24:27.491925+00:00
-- url     : https://prove2.me/submissions/6c2001bf-ab9e-4267-bb20-f1ff68896389

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_f5.hex_c8.Thm_Auto_aux_dominatingGaussianTerm_memW0
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_2e.hex_55.Thm_Auto_fintype_plane_product_memW0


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
    MemW0 (aux_augmentedLastBaseKernel γ i ι w b m j) := by
  let A : Fin γ.k → RealPlane → ℝ := fun q =>
    if q < i then gammaGaussian γ q j else if q = i then
      aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j
    else gammaGaussian γ q (j - 1)
  have hA (q : Fin γ.k) : MemW0 (A q) := by
    by_cases hlt : q < i
    · simpa [A, hlt] using aux_gammaGaussian_memW0 γ q j
    by_cases hqi : q = i
    · subst q
      simpa [A, hlt] using aux_dominatingGaussianTerm_memW0
        (w.scales b m) (w.scales_in_A b hb m) (w.orientation b) j
    · simpa [A, hlt, hqi] using aux_gammaGaussian_memW0 γ q (j - 1)
  have hprod : MemW0 (fun x : RealVector γ.k × RealVector γ.k =>
      ∏ q, A q (x.1 q, x.2 q)) :=
    fintype_plane_product_memW0 γ.k A hA
  change MemW0 (fun x : RealVector γ.k × RealVector γ.k =>
    ∏ q, if q < i then gammaGaussian γ q j (x.1 q, x.2 q)
      else if q = i then
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 q, x.2 q)
      else gammaGaussian γ q (j - 1) (x.1 q, x.2 q))
  simpa only [A, ite_apply] using hprod
end Auto
