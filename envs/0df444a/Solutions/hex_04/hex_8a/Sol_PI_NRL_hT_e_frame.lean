-- Prove2me | solution 1 for PI.NRL.hT_e_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:20:56.428601+00:00
-- url     : https://prove2.me/submissions/7af87401-3411-445a-ad2d-c3571cc04c37

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
namespace PI.NRL
theorem _root_.solution (F : LFlag S r T) (a : Fin r) (b : Fin (r + 1)) : S.hT (F.fl.e a) (frame F b) = 0 := by
  show S.hT (F.fl.e a) (Fin.snoc (α := fun _ => S.V) F.fl.e F.fl.z b) = 0
  cases b using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact F.fl.z_orth a
  | cast c =>
    rw [Fin.snoc_castSucc]
    exact F.fl.e_iso a c
end PI.NRL
