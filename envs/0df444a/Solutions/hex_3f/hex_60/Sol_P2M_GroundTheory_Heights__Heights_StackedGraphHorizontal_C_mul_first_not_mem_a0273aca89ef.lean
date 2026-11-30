-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_C_mul_first_not_mem_a0273aca89ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:51.481108+00:00
-- url     : https://prove2.me/submissions/b64211fa-469f-4cb8-b47e-d1ae718e0787

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Theorems.hex_3a.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_minor_mem_2b64cbc16f0e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedGraphHorizontal
theorem _root_.solution {P : Ideal (MRing (dualBlocks T))} {a : T → ℤ} (ha : ∀ t, a t ≠ 0)
    {W : Ideal (MRing (stackedBlocks T))} (hW : W.IsPrime) (hhor : IsHorizontal W)
    (hΓ : graphIdeal P (linForm (stackedDiag a)) ≤ W) {j l : T} (hj : graphFirst j ∉ W)
    (hl : graphSecond l ∉ W) : C (a l) * graphFirst l ∉ W := by
  have hC : ∀ c : ℤ, c ≠ 0 → (C c : MRing (stackedBlocks T)) ∉ W := by
    intro c hc h
    have h' : c ∈ W.comap (C : ℤ →+* MRing (stackedBlocks T)) := h
    rw [hhor] at h'
    exact hc h'
  intro h
  have hm := hΓ (TopDualSimpleStacked.minor_mem P a l j)
  have h2 : graphSecond l * (C (a j) * graphFirst j) ∈ W := by
    have := W.add_mem hm (W.mul_mem_left (graphSecond j) h)
    rwa [sub_add_cancel] at this
  rcases hW.mem_or_mem h2 with h3 | h3
  · exact hl h3
  · rcases hW.mem_or_mem h3 with h4 | h4
    · exact hC _ (ha j) h4
    · exact hj h4
end GroundTheory.Heights₂.Heights.StackedGraphHorizontal
