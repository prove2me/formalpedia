-- Prove2me | solution 1 for P2M_Formalism_IndefR_Fin_PDA_one_ne_zero__793b707acc59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:43.579705+00:00
-- url     : https://prove2.me/submissions/04ff97cf-9c4b-4328-a4b9-0a86c410850c

import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_7c.hex_ab.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDualOfBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDA
open Formalism.IndefR.Fin Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDA
theorem _root_.solution : (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 := by
  rw [← FractionalIdeal.coeIdeal_top]; exact FractionalIdeal.coeIdeal_ne_zero.2 top_ne_bot
end Formalism.IndefR.Fin.PDA
