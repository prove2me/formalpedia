-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.isDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:08:49.653736+00:00
-- url     : https://prove2.me/submissions/ac145e1b-c2c2-4405-991e-c9be0fc6b43f

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_db.hex_ef.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_reg
import Theorems.hex_a9.hex_e5.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution : IsDomain (etaleColimit R K) := by
  have : NoZeroDivisors (etaleColimit R K) := ⟨fun {a b} h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · obtain ⟨c, r, hr, hc⟩ := exists_dvd ha
      exact Or.inr (reg hr (by rw [← hc]; linear_combination c * h))⟩
  exact NoZeroDivisors.to_isDomain _
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
