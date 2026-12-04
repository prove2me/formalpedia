-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.symplO_smul_right_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:49.467509+00:00
-- url     : https://prove2.me/submissions/b665730c-743b-4406-a0ee-de4e6fef88ad

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_f6.hex_17.Thm_P2M_Formalism_IndefR_Fin_VacEx_cA_cA__51b3fb2f2097
import Theorems.hex_ac.hex_db.Thm_Formalism_IndefR_Fin_VacEx_symplO_smul_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
variable {S T}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (c : AE D) (a b : WO S T) : symplO S T a (c • b) = symplO S T (cA D c • a) b := by
  rw [symplO_smul_adj, cA_cA']
end Formalism.IndefR.Fin.VacEx
