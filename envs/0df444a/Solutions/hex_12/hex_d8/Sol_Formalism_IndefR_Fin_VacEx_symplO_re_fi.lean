-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.symplO_re_fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:48.253662+00:00
-- url     : https://prove2.me/submissions/38544532-fa40-410e-aa71-5798974c7d5d

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_01.hex_6e.Thm_Formalism_IndefR_Fin_VacEx_symplOH_add_self
import Theorems.hex_ef.hex_22.Thm_Formalism_IndefR_Fock_DRho_symplOH_real_fin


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
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (r z : WO S T) (hr : ∀ i j, finPart D (r i j) = 0) (hz : ∀ i j, infPart D (z i j) = 0) :
    symplO S T r z = 0 ∧ symplO S T z r = 0 := by
  obtain ⟨h1, h2⟩ := Fock.DRho.symplOH_real_fin S T r z hr hz
  constructor
  · rw [← symplOH_add_self, h1, add_zero]
  · rw [← symplOH_add_self, h2, add_zero]
end Formalism.IndefR.Fin.VacEx
