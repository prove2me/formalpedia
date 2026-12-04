-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.countable_ratL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:58.044709+00:00
-- url     : https://prove2.me/submissions/012e79b6-80a6-48ec-8b2d-0a783d328d33

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution (V W : HSp D) : Countable (ratL V W) := by
  haveI : Countable D.host.E := (Module.finBasis ℚ D.host.E).equivFun.injective.countable
  haveI : Countable (Matrix (Fin V.rank) (Fin W.rank) D.host.E) :=
    inferInstanceAs (Countable (Fin V.rank → Fin W.rank → D.host.E))
  have h : (ratL V W : Set (WA V W)).Countable := by
    unfold ratL
    rw [AddMonoidHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype
end Formalism.IndefR.PHeisFC
