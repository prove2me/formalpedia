-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.landherrSmall_of_hasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:52:41.881087+00:00
-- url     : https://prove2.me/submissions/73dbc916-b706-4700-8598-d41073073a2e

import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (h : LandherrHasse D) : LandherrSmall D := by
  letI := D.host.cmStar
  intro W hW hsig _
  obtain ⟨b, -, hb⟩ := h W hW hsig
  exact ⟨b, hb⟩
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
