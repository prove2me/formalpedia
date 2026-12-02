-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagDiv_proof_bffe75c3999a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:15:13.275557+00:00
-- url     : https://prove2.me/submissions/0895224a-d93b-471c-b053-37a098351663

import Mathlib
import Definitions.hex_ac.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagDiv
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_80.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagDiv
import Theorems.hex_a3.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalDivisor_divCycle_eq_ite_b6e2753e1eda
import Theorems.hex_4a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_not_mem_ker_iff_aeval_ne_69965e549228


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalDivisor
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagDiv
theorem _root_.solution (hF : DiagForms.Statement) (hO : DiagOrd.Statement) : DiagDiv.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hS hG hD hx a ha
  refine ⟨hF Ω ι ν κ E Φ x B e φ δ hS hG hD hx a ha, ?_⟩
  intro n g h hg hh hP hq
  obtain ⟨hΔ, hW⟩ := hO Ω ι ν κ E Φ x B e φ δ hS hG hD hx a ha n g h hg hh hP hq
  have hPp : (T.wwIdeal x δ e φ (a 0) (a 1)).IsPrime := RingHom.ker_isPrime _
  have ht : T.diagSec a ≠ 0 := by
    unfold T.diagSec
    exact sub_ne_zero.mpr (fun h01 => absurd (ha.injective h01) (by decide))
  have hgP : g ∉ T.wwIdeal x δ e φ (a 0) (a 1) := by
    have hh' := (DiagRAux.not_mem_ker_iff_aeval_ne _ h _ hh).1 hP
    exact (DiagRAux.not_mem_ker_iff_aeval_ne _ g _ hg).2 (hq ▸ mul_ne_zero ht hh')
  ext W
  have hcg := divCycle_eq_ite (s := g) hP W
  have hch := divCycle_eq_ite (s := h) hgP W
  rw [mul_comm h g] at hch
  simp only [T.toZCycle, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.single_apply, hcg, hch]
  by_cases hWm : W ∈ divSupp (T.wwIdeal x δ e φ (a 0) (a 1)) (g * h)
  · rw [if_pos hWm, if_pos hWm, hW W hWm]
    simp only [eq_comm]
  · rw [if_neg hWm, if_neg hWm, if_neg (fun h' : T.wwIdeal x δ e φ (a 0) (a 0) = W => hWm (h' ▸ hΔ))]
    simp
end DiagDiv
end GroundTheory.Heights₂.Heights.Inter
