-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.tw_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:53:28.383395+00:00
-- url     : https://prove2.me/submissions/20aff763-4cb3-4a48-a0d7-90bd4f5cc061

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_apply
import Theorems.hex_d3.hex_f3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_Pm_up
import Theorems.hex_03.hex_9d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_Pm_Z
import Theorems.hex_71.hex_f6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_isom
import Theorems.hex_8b.hex_4f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_isom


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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  {F : Formalism.MainNotions.S.FlagG S r T} {F' : Formalism.MainNotions.S.FlagG S r T'} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (hLl : Formalism.MainNotions.S.IsLoUni L) (hL : IsUnit L.det) (hZ : IsUnit (Formalism.MainNotions.S.Zhat F F').det)
    (hG : IsUnit (gramOf (gg F F')).det) (β : Matrix.GeneralLinearGroup (Fin (r + 1)) E)
    (hβ : Formalism.MainNotions.S.IsLoUni (β : Matrix (Fin (r + 1)) (Fin (r + 1)) E))
    (hP' : Formalism.MainNotions.S.IsUpUni (P'm F F' L (β : Matrix (Fin (r + 1)) (Fin (r + 1)) E))) (x y : S.V) :
    S.hT (tw F F' L hL hZ hG β x) (tw F F' L hL hZ hG β y) = S.hT x y := by
  rw [tw_apply, tw_apply]
  exact sL_isom _ hG _ (UU_isom (F := F) (F' := F') (Pm_up hLl hβ) hP' (Pm_Z hL hZ (Matrix.isUnits_det_units β))) x y
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
