-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.dvd_of_not_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:53.866432+00:00
-- url     : https://prove2.me/submissions/0786d6e5-2056-4f60-9e4c-5dba5e341ae2

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd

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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {o : X.G.O} (h : ¬ IsUnit o) : X.vp ∣ o := by
  have hm : o ∈ IsLocalRing.maximalIdeal X.G.O :=
    (IsLocalRing.mem_maximalIdeal o).mpr (mem_nonunits_iff.mpr h)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer X.vp).mp X.unif,
    Ideal.mem_span_singleton] at hm
  exact hm
end Formalism.MainNotions.FormalGroupSystem.Pf
