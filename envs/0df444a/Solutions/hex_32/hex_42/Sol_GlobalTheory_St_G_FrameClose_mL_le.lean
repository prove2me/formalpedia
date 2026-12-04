-- Prove2me | solution 1 for GlobalTheory.St.G.FrameClose.mL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:56:52.10149+00:00
-- url     : https://prove2.me/submissions/4bcf274f-46f6-4bc7-8a60-9153c7365c71

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Theorems.hex_94.hex_65.Thm_GlobalTheory_St_G_FrameClose_nat_smul_mem
import Theorems.hex_ec.hex_69.Thm_GlobalTheory_RowIndex_mem_mL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrameClose
variable {I : AutInst}
namespace GlobalTheory.St.G.FrameClose
theorem _root_.solution (g : ℕ) : Formalism.L2.SG.HidaSetting.mL I g ≤ I.Lf := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := GlobalTheory.RowIndex.mem_mL.1 hx
  exact nat_smul_mem g hz
end GlobalTheory.St.G.FrameClose
