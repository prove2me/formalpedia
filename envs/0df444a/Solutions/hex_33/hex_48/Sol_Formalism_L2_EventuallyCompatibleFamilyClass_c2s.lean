-- Prove2me | solution 1 for Formalism.L2.EventuallyCompatibleFamilyClass.c2s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:39.448614+00:00
-- url     : https://prove2.me/submissions/42a49706-ef9c-4776-9e8c-363a60505dab

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_26.hex_b4.Def_Formalism_LocalToGlobal_RatioJoints_IsRatioAt
import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Theorems.hex_4e.hex_07.Thm_Formalism_L2_TiedSJ_tiedS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2
open Formalism.L2.Joints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
namespace Formalism.L2
namespace EventuallyCompatibleFamilyClass
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : EventuallyCompatibleFamilyClass Fm) : LinkedFamiliesLevelClass Fm :=
  let ⟨x0, hx0⟩ := h; ⟨x0, fun x hx h0 i => (hx0 x hx h0 i).tiedS⟩
end EventuallyCompatibleFamilyClass
end Formalism.L2
