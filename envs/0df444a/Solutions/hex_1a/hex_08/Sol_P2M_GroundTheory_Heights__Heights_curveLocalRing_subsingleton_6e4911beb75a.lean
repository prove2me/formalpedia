-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_curveLocalRing_subsingleton_6e4911beb75a
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T05:04:36.157286+00:00
-- url     : https://prove2.me/submissions/bf0bb997-c606-4fca-8eed-b8e9d94e55ea

import Mathlib
import Definitions.hex_d6.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceObjects
import Definitions.hex_04.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveNormalisationLength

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
open MvPolynomial ComplexSets
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (I : Ideal (MvPolynomial (Fin n) ℂ)) (q : Fin n → ℂ)
    (hq : q ∉ zeroSet I) : Subsingleton (curveLocalRing I q) := by
  simp only [zeroSet, Set.mem_ofPred_eq, not_forall] at hq
  obtain ⟨g, hg, hgq⟩ := hq
  unfold curveLocalRing
  rw [Ideal.Quotient.subsingleton_iff]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg)
    (IsLocalization.map_units _ (⟨g, fun h ↦ hgq (RingHom.mem_ker.1 h)⟩ : (RingHom.ker (eval q)).primeCompl))
end GroundTheory.Heights₂.Heights
