-- Prove2me | solution 1 for LateralTheory.KummerTheory.CokPf.stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:24:53.131216+00:00
-- url     : https://prove2.me/submissions/d9f9a713-55ce-4058-b35d-c2e159fbdc66

import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
import Definitions.hex_61.hex_83.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfCok
import Theorems.hex_9f.hex_87.Thm_LateralTheory_KummerTheory_CokPf_T_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.CokPf
variable (l : ℕ) [Fact l.Prime]
namespace LateralTheory.KummerTheory.CokPf
theorem _root_.solution (E : Spc) (n i : ℤ) [Module.Finite ℤ_[l] (Hl l E n i)] :
    ∃ K : ℕ, ∀ m, T l E n i m ≤ T l E n i K := by
  have : IsNoetherian ℤ_[l] (Hl l E n i) := inferInstance
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.mpr this ⟨T l E n i, T_mono l E n i⟩
  refine ⟨K, fun m => ?_⟩
  rcases le_total m K with h | h
  · exact T_mono l E n i h
  · exact (hK m h).symm.le
end LateralTheory.KummerTheory.CokPf
