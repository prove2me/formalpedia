-- Prove2me | solution 1 for Auto.aux_sandwichLMultiplierPartial_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:11.093418+00:00
-- url     : https://prove2.me/submissions/47a6b8a6-0924-4414-bb94-4d5718e682a4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_53.hex_3e.Thm_Auto_lMultiplier_memDoubleSequence
public import Theorems.hex_05.hex_07.Thm_Auto_sandwichSumsL1
public import Theorems.hex_1c.hex_b0.Thm_Auto_sumLMultiplierConvergenceL1


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun N : ℕ =>
      eLpNorm (sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i j N -
        sandwichKernel γ (hMultiplier γ) i j) 1 volume) atTop (nhds 0) := by
  let ι₀ : MultiplierIndex γ := ⟨(0, 0), by simp [multiplierIndexSet]⟩
  exact sandwichSumsL1 γ (hMultiplier γ) (lMultiplier γ)
    (hMultiplier_memDoubleSequence γ)
    (fun ι => lMultiplier_memDoubleSequence γ ι)
    (by
      intro i j
      change Tendsto (fun N : ℕ =>
        eLpNorm (lMultiplierPartialSum γ i j N - hMultiplier γ i j) 1 volume)
        atTop (nhds 0)
      exact (sumLMultiplierConvergenceL1 γ ι₀).2 i j)
    i j
end Auto
