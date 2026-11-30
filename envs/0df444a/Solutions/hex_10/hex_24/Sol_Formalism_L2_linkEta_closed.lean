-- Prove2me | solution 1 for Formalism.L2.linkEta_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:04:28.258146+00:00
-- url     : https://prove2.me/submissions/a5abc425-b84f-40ba-b8a5-59dabf478d86

import Definitions.hex_6d.hex_ed.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
import Definitions.hex_91.hex_1e.Def_ReciprocityTheory_ReductiveGroups_LocalHeights_Imports
import Definitions.hex_75.hex_26.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_EtaClosed
import Theorems.hex_2c.hex_74.Thm_Formalism_L2_linkEtaTw_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (hfam : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ (M : MtFam (Fm.D x i)) (_ : NormalizedLocalCompatibility (Fm.D x i) M),
      HeckeTied (Fm.D x i) M) :
    Formalism.MainNotions.LinkEta Fm := by
  exact linkEtaTw_closed Fm hfam
end Formalism.L2
