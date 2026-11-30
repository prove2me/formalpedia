-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.gdd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:53.490477+00:00
-- url     : https://prove2.me/submissions/af0fd571-ba75-4c73-9f32-d8cca5e837bc

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_88.hex_7a.Thm_Formalism_FourierDecayAlt_P_S6x2_idl_ne_zero
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_ee.hex_72.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gdd_eq_idl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (a b : ℤ) : gdd (D := D) a b ≠ 0 := by
  let _ := cmE D
  rw [gdd_eq_idl]
  exact Formalism.FourierDecayAlt.P.S6x2.idl_ne_zero D.host.E _ a b (gS_pos D)
end Formalism.MainNotions.BridgeLemma
