-- Prove2me | solution 1 for GlobalTheory.PoincareTrunc.smoothTrunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:32.599397+00:00
-- url     : https://prove2.me/submissions/143d2a1f-e3cb-48fe-8c8b-39bc114aeecd

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmoothStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplementStatement
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
import Theorems.hex_35.hex_13.Thm_GlobalTheory_PoincareTrunc_smooth_trunc_of_parts
import Theorems.hex_22.hex_0b.Thm_GlobalTheory_T_boundary_potential_psh
import Theorems.hex_2a.hex_5e.Thm_GlobalTheory_T_boundary_sublevel_closure_complement
import Theorems.hex_12.hex_56.Thm_GlobalTheory_T_potential_boundary_smooth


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
open GlobalTheory GlobalTheory.PoincareTrunc
namespace GlobalTheory.PoincareTrunc
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∃ (w : ℕ → X → ℝ) (K : ℝ) (O : ℕ → Set X),
      (∀ R, A.Smooth (w R)) ∧ (∀ R, IsPsh A (α + LocPot.ofFun (w R))) ∧
      (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) ∧
      (∀ R, IsOpen (O R)) ∧ Monotone O ∧ (∀ R, O R ⊆ (boundary σ)ᶜ) ∧
      (∀ x, x ∉ boundary σ → ∃ R, x ∈ O R) ∧
      (∀ R, ∀ x ∈ O R, w R x = pFun Λ σ c x / 2) :=
  smooth_trunc_of_parts GlobalTheory.T.potential_boundary_smooth GlobalTheory.T.boundary_potential_psh GlobalTheory.T.boundary_sublevel_closure_complement
end GlobalTheory.PoincareTrunc
