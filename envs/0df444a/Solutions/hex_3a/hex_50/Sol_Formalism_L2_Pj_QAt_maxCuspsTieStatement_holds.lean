-- Prove2me | solution 1 for Formalism.L2.Pj.QAt.maxCuspsTieStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:17.686797+00:00
-- url     : https://prove2.me/submissions/2cb941a0-e737-4ff5-a677-3fc0313af862

import Definitions.hex_76.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpanRatSmulMem
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_23.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsTie
import Theorems.hex_db.hex_cb.Thm_Formalism_L2_Pj_FJ_dualZE_eq
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_20.hex_65.Thm_Formalism_L2_Pj_FJ_trBE_nondeg
import Theorems.hex_fe.hex_68.Thm_Formalism_L2_Pj_FJ_trBE_symm
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_FJ_xcFD_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj.FJ
namespace Formalism.L2.Pj.QAt
theorem _root_.solution : MaxCuspsTieStatement := by
  intro D T j cu
  have h1 : WeightFamilies.dualZ D (T.Xc j cu) = dualZE (XcFD 1 cu.1.2) := rfl
  rw [h1, dualZE_eq, xcFD_restrict]
  obtain ⟨ι, _, b, hb⟩ :=
    exists_basis (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) one_ne_zero cu.1.2
  rw [← hb, LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ (trBE_nondeg _) (trBE_symm _) b,
    hb, Submodule.coe_restrictScalars]
end Formalism.L2.Pj.QAt
