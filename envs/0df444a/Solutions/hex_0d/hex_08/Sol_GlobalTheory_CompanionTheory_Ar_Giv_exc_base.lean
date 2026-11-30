-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.exc_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:36.784337+00:00
-- url     : https://prove2.me/submissions/e83ed3aa-50f5-46b7-9ebf-ee8a851bfa34

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
import Theorems.hex_54.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_lead_of_coords
import Theorems.hex_61.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Giv_centre_mem_of_coords
import Theorems.hex_86.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graph_bihomog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : DualStackedExcBase.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab k _ ρ π y₀ m g α M hco
  refine sup_le ?_ ?_
  · intro f hf
    obtain ⟨s, G, rfl, hG⟩ := graph_bihomog K i F F' T b b' a hab f hf
    rw [linPrime, RingHom.mem_ker, map_sum]
    exact Finset.sum_eq_zero fun p hp => lead_of_coords hco (hG p hp).1 (hG p hp).2
  · rw [Ideal.span_le, Set.range_subset_iff]
    exact centre_mem_of_coords hab hco
end GlobalTheory.CompanionTheory.Ar.Giv
