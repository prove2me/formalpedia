-- Prove2me | solution 1 for GlobalTheory.Published.IsGoodCMCurve.field_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T20:34:10.173469+00:00
-- url     : https://prove2.me/submissions/1b26dbd4-21c5-4f2b-85a3-0104e1d7cc61

import Mathlib
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_Published_IsIntegersLattice_j_eq
import Theorems.hex_99.hex_fd.Thm_GlobalTheory_Published_IsGoodCMCurve_j_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Published
variable {p : ℕ}
variable {F : IntermediateField ℚ ℂ} {A : WeierstrassCurve F}
namespace GlobalTheory.Published
namespace IsGoodCMCurve
theorem _root_.solution (h : IsGoodCMCurve p F A) {L : PeriodPair}
    (hL : IsIntegersLattice p L) : F = ℚ⟮(latticeCurve L).j⟯ := by
  obtain ⟨_, _, L₀, hL₀, hF, _⟩ := h
  rw [hF, hL₀.j_eq hL]
end IsGoodCMCurve
end GlobalTheory.Published
