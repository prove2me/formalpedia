-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:22.493145+00:00
-- url     : https://prove2.me/submissions/df60cf0d-9f86-47d2-b9f4-ec72d2ebf2e7

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Theorems.hex_81.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
namespace GlobalTheory.CompanionTheory.Ar.PB
namespace IsFormQuot
theorem _root_.solution {s : Φ} (hs : IsFormQuot y s) : IsFormQuot y s⁻¹ := by
  by_cases h0 : s = 0
  · rw [h0, inv_zero]
    exact IsFormQuot.zero
  · obtain ⟨d, g, h, hg, hh, hy, e⟩ := hs
    refine ⟨d, h, g, hh, hg, by rw [e]; exact mul_ne_zero h0 hy, ?_⟩
    rw [e]
    field_simp
end IsFormQuot
end GlobalTheory.CompanionTheory.Ar.PB
