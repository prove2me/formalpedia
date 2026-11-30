-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pairRing_of_mem_domRing_4714af52f631
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:12:49.731627+00:00
-- url     : https://prove2.me/submissions/a20c7a03-c569-47a2-bdae-0d7e11f48287

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_eb.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_pow_mem_pairRing_8d159c224831

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {i' : Fin (N' + 1)} (hi' : x' i' ≠ 0) {i : Fin (N + 1)} (hi : x i ≠ 0)
    {a : Ω} (ha : a ∈ Kleiman.domRing S x x' i) : a ∈ pairRing S x' x i' i := by
  rw [Kleiman.domRing, Kleiman.ampleRing] at ha
  obtain ⟨k, hk⟩ := Set.mem_iInter.mp ha (Kleiman.singleChart hi')
  rw [one_mul] at hk
  have := div_pow_mem_pairRing hi' i k _ hk
  rwa [mul_div_assoc, div_self (pow_ne_zero k hi), mul_one] at this
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
