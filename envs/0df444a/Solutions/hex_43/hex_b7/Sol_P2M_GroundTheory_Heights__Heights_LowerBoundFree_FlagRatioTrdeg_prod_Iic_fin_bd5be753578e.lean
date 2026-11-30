-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_prod_Iic_fin_bd5be753578e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:22.156749+00:00
-- url     : https://prove2.me/submissions/e241b172-baa2-4f83-83e3-699369ac7dc8

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution {M : Type} [CommMonoid M] {m : ℕ} (f : Fin m → M) (j : Fin m) :
    ∏ a ∈ Finset.Iic j, f a = ∏ r : Fin (j + 1), f ⟨r, by have := r.2; have := j.2; omega⟩ := by
  refine Finset.prod_bij' (fun a ha => ⟨a, by have := Finset.mem_Iic.1 ha; rw [Fin.le_def] at this; omega⟩)
    (fun r _ => ⟨r, by have := r.2; have := j.2; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro r _; rw [Finset.mem_Iic, Fin.le_def]; have := r.2; simp only; omega
  · intro a _; rfl
  · intro r _; rfl
  · intro a _; rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
