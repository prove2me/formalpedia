-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.act_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:24:31.238252+00:00
-- url     : https://prove2.me/submissions/2969c39b-a84d-4d41-92b6-e729c5820f27

import Mathlib
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Definitions.hex_e5.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActRow
import Theorems.hex_60.hex_0a.Thm_Formalism_L2_SG_Pf_Act_isoG_one
import Theorems.hex_ea.hex_88.Thm_Formalism_L2_SG_Pf_Act_tmap_id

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.NormCut Formalism.L2.SG.PackageTie2 Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
variable {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (q : {Λ // Λ ∈ Y.what₂ u'}) (t : TT Y u u') :
    KernelOfEmbedding.act Y q ⟨1, one_mem_gamL (Y.cs u') q⟩ t = t :=
  tmap_id _ _ rfl isoG_one t
end Formalism.L2.SG.Pf.Act
