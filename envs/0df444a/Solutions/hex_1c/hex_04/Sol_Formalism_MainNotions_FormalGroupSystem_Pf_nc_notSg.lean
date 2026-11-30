-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nc_notSg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:30.875083+00:00
-- url     : https://prove2.me/submissions/7e98f914-6e15-4cae-aac8-a1d414162756

import Definitions.hex_e2.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcCGNonneg
import Definitions.hex_c5.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcTsumOdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {T p : ℕ} (hg : GIdx D.host T p) : ¬ Formalism.MainNotions.G.IsSg D p := by
  intro h
  have h1 : D.host.cls p = PrimeClass.inertClass := hg.2.2.1
  unfold Formalism.MainNotions.G.IsSg at h
  rw [h1] at h
  exact absurd h (by decide)
end Formalism.MainNotions.FormalGroupSystem.Pf
