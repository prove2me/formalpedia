-- Prove2me | solution 1 for GlobalTheory.T.boundary_potential_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:10:02.028703+00:00
-- url     : https://prove2.me/submissions/5e344ede-5d76-4111-acac-59bf41c22509

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPsh
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
import Theorems.hex_72.hex_a5.Thm_GlobalTheory_PoincareLevi_levi_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (x : X) (j : Fin A.n), ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (α.U x ∩ (boundary σ)ᶜ),
      ∀ w : Fin d → ℂ, 0 ≤ levi ((fun z => α.φ x z + pFun Λ σ c z / 2) ∘ (A.chart j).symm) y w := by
  first | exact @GlobalTheory.PoincareLevi.levi_nonneg | exact GlobalTheory.PoincareLevi.levi_nonneg | (intros; apply GlobalTheory.PoincareLevi.levi_nonneg <;> assumption)
end _root_.GlobalTheory.T
