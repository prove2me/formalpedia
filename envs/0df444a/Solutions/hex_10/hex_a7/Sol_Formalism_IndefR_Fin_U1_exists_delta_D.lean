-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.exists_delta_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:22.606132+00:00
-- url     : https://prove2.me/submissions/b6b60ccf-b878-4a04-9a05-036795df142f

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Theorems.hex_d4.hex_ed.Thm_Formalism_IndefR_Fin_U1_sig_sig
import Theorems.hex_1e.hex_a8.Thm_Formalism_IndefR_Fin_U1_sig_fix
import Theorems.hex_43.hex_7d.Thm_Formalism_IndefR_Fin_U1_exists_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7}
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (D : D7) : ∃ δ : D.host.E, D.sp.cm.sig δ = -δ ∧ δ ≠ 0 :=
  exists_delta D.sp.cm.sig (sig_sig D) (sig_fix D) D.sp.cm.deg2
end Formalism.IndefR.Fin.U1
