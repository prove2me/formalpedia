-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.base_wach_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:32:23.565815+00:00
-- url     : https://prove2.me/submissions/19276b85-622d-4446-8d2e-14bd46a17d8d

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Theorems.hex_14.hex_5a.Thm_Formalism_RepresentationBoundsCohomology_N1_base_facts_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : BaseWach := by
  intro O A _ _ _ S
  obtain ⟨-, -, h3, h4, -, t, h6, h7⟩ := base_facts_holds O A S
  refine ⟨⟨1, ?_⟩, h4, fun hrad => ⟨1 + S.X * t, h7 hrad, ⟨t, rfl⟩, ?_⟩⟩
  · show S.φ S.X = S.X * S.Q ^ 1 * 1
    rw [h3]; ring
  · show S.γ S.Q = (1 + S.X * t) * S.Q
    rw [h6]; ring
end Formalism.RepresentationBoundsCohomology.N1
