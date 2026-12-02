-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_of_mem_divSupp_divSupp_10d481033fab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:41:49.791652+00:00
-- url     : https://prove2.me/submissions/c44953eb-87ca-4cec-b0d6-588bf1fcc88d

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_6f.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_isRelevant_of_le_9723e06f73a7
import Theorems.hex_5b.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_dim_of_mem_minimalPrimes_45eaf6f19df9
import Theorems.hex_80.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_not_mem_of_mem_divSupp_cec28e66e1a5
import Theorems.hex_08.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_isRelevant_of_le
import Theorems.hex_42.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_not_lt_of_dim_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
theorem _root_.solution {P W U : Ideal (MRing ι)} [P.IsPrime]
    {s s' : MRing ι} {m : ℕ} (hP : ringKrullDim (MRing ι ⧸ P) = ((m + 2 : ℕ) : WithBot ℕ∞))
    (hs : s ∉ P) (hs' : s' ∉ P) (hnc : ∀ W, W ∈ divSupp P s → W ∉ divSupp P s')
    (hW : W ∈ divSupp P s) (hU : U ∈ divSupp W s') :
    U ∈ (P ⊔ Ideal.span {s} ⊔ Ideal.span {s'}).minimalPrimes := by
  haveI := hW.1.1.1
  have hWd := dim_of_mem_minimalPrimes (m := m + 1) hP hs hW.1
  have hUd := dim_of_mem_minimalPrimes hWd (not_mem_of_mem_divSupp hs' hnc hW) hU.1
  have hWU : W ≤ U := le_sup_left.trans hU.1.1.2
  have hle : P ⊔ Ideal.span {s} ⊔ Ideal.span {s'} ≤ U :=
    sup_le (hW.1.1.2.trans hWU) (le_sup_right.trans hU.1.1.2)
  refine ⟨⟨hU.1.1.1, hle⟩, fun Q ⟨hQ, hQle⟩ hQU => ?_⟩
  by_contra hUQ
  have hlt : Q < U := lt_of_le_of_ne hQU fun e => hUQ (le_of_eq e.symm)
  obtain ⟨W', hW', hW'Q⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQle)
  have hW'd : W' ∈ divSupp P s := ⟨hW', isRelevant_of_le hU.2 (hW'Q.trans hQU)⟩
  obtain ⟨Q', hQ', hQ'Q⟩ := Ideal.exists_minimalPrimes_le
    (sup_le hW'Q (le_sup_right.trans hQle) : W' ⊔ Ideal.span {s'} ≤ Q)
  haveI := hW'.1.1
  have h1 := dim_of_mem_minimalPrimes (m := m + 1) hP hs hW'
  have h2 := dim_of_mem_minimalPrimes h1 (not_mem_of_mem_divSupp hs' hnc hW'd) hQ'
  haveI := hQ'.1.1
  haveI := hU.1.1.1
  exact DivisorCycleSwap.not_lt_of_dim_eq (hQ'Q.trans_lt hlt) h2 hUd
end GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
