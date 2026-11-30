-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.localSmoothingValue_eventually_eq_of_stable_minimizers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:37:30.312624+00:00
-- url     : https://prove2.me/submissions/6fbfb0c5-377f-417a-b0e9-aea1b13eb260

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Theorems.hex_1d.hex_28.Thm_V7_Stage5AboveTwoLower_S5ARepair_localSmoothingValue_eq_of_minimizer

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {chi : ℝ} {ell₁ ell₂ : Point d → ℝ}
    {x : Point d}
    (heq : ∀ u, lpNorm p u ≤ chi → ell₁ (x + u) = ell₂ (x + u))
    (hstable : ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p (y + v₁ - x) ≤ chi ∧
      lpNorm p (y + v₂ - x) ≤ chi) :
    localSmoothingValue kernel chi ell₁ =ᶠ[nhds x]
      localSmoothingValue kernel chi ell₂ := by
  filter_upwards [hstable] with y hy
  rcases hy with ⟨v₁, v₂, hmin₁, hmin₂, hv₁, hv₂⟩
  have heq₁ : ell₁ (y + v₁) = ell₂ (y + v₁) := by
    convert heq (y + v₁ - x) hv₁ using 1 <;> abel
  have heq₂ : ell₁ (y + v₂) = ell₂ (y + v₂) := by
    convert heq (y + v₂ - x) hv₂ using 1 <;> abel
  have hcost₁ : smoothingCost kernel chi ell₁ y v₁ =
      smoothingCost kernel chi ell₂ y v₁ := by
    unfold smoothingCost
    rw [heq₁]
  have hcost₂ : smoothingCost kernel chi ell₁ y v₂ =
      smoothingCost kernel chi ell₂ y v₂ := by
    unfold smoothingCost
    rw [heq₂]
  rw [localSmoothingValue_eq_of_minimizer kernel chi ell₁ y v₁ hmin₁,
    localSmoothingValue_eq_of_minimizer kernel chi ell₂ y v₂ hmin₂]
  apply le_antisymm
  · calc
      smoothingCost kernel chi ell₁ y v₁ ≤
          smoothingCost kernel chi ell₁ y v₂ := hmin₁ v₂
      _ = smoothingCost kernel chi ell₂ y v₂ := hcost₂
  · calc
      smoothingCost kernel chi ell₂ y v₂ ≤
          smoothingCost kernel chi ell₂ y v₁ := hmin₂ v₁
      _ = smoothingCost kernel chi ell₁ y v₁ := hcost₁.symm
end V7.Stage5AboveTwoLower.S5ARepair
