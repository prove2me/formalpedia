-- Prove2me | solution 1 for GlobalTheory.Mem.SymChar.EwZero.Lq_le_wLf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:07:15.855506+00:00
-- url     : https://prove2.me/submissions/9adc8901-d913-4d17-a4f7-78dd442eae20

import Mathlib
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
import Definitions.hex_60.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFwdPf
import Definitions.hex_4c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMemPlaceIdealSpanOfNeOne
import Theorems.hex_5c.hex_66.Thm_Formalism_L2_SG_Pf_RowDictPf_wLat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymChar.EwZero
variable {D : D7}
open Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.RowDictPf
namespace GlobalTheory.Mem.SymChar.EwZero
theorem _root_.solution (X : HidaSetting D) (w : HeightOneSpectrum (𝓞 D.host.E)) :
    Lq X.B.I (wB X w) ≤ wLf X w := by
  show Formalism.MainNotions.S.lamAf (F := X.B.I.F) (wLat0 X.B.I (wB X w)) ≤ Formalism.MainNotions.S.lamAf (F := X.B.I.F) (wLat X w)
  rw [wLat_eq]
end GlobalTheory.Mem.SymChar.EwZero
