-- Prove2me | solution 1 for Formalism.IndefR.Fin.frMapO_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:58.676237+00:00
-- url     : https://prove2.me/submissions/440278f8-732d-4e0f-8c19-546dad3d1b63

import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_62.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FrameInt
import Theorems.hex_1c.hex_18.Thm_Formalism_IndefR_Fin_frMapO_add
import Theorems.hex_cd.hex_48.Thm_Formalism_IndefR_Fin_frMapO_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
namespace Formalism.IndefR.Fin
theorem _root_.solution (k : ℕ) (x : WO S T) : frMapO S T βS βT (k • x) = k • frMapO S T βS βT x := by
  induction k with
  | zero => rw [zero_smul, zero_smul, frMapO_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, frMapO_add, ih]
end Formalism.IndefR.Fin
