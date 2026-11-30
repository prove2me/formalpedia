-- Prove2me | solution 1 for Auto.aux_augmentedIncreaseParameters_gammaGaussian_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:46.9354+00:00
-- url     : https://prove2.me/submissions/17fbd819-dfda-4bdb-9d37-6d7306153ce6

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_3c.hex_8c.Thm_Auto_aux_augmentedIncreaseParameters_orientation_castSucc
public import Theorems.hex_ce.hex_95.Thm_Auto_aux_augmentedIncreaseParameters_scales_castSucc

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
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ)
    (hb : b ∈ w.B) (m : Fin 2 → ℕ) (q : Fin γ.k) (j : ℤ) (v : RealPlane) :
    gammaGaussian (aux_augmentedIncreaseParameters γ i ι w b hb m) q.castSucc j v =
      if q < i then gammaGaussian γ q j v
      else if q = i then
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v
      else gammaGaussian γ q (j - 1) v := by
  unfold gammaGaussian
  rw [aux_augmentedIncreaseParameters_scales_castSucc,
    aux_augmentedIncreaseParameters_orientation_castSucc]
  by_cases hqi : q = i
  · subst q
    simp [aux_dominatingGaussianTerm]
  · by_cases hlt : q < i
    · simp [hlt, hqi]
    · simp [hlt, hqi]
end Auto
