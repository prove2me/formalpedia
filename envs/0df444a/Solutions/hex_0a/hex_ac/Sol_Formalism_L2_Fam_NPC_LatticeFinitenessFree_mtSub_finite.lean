-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.LatticeFinitenessFree.mtSub_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:57.622702+00:00
-- url     : https://prove2.me/submissions/c8b9cc0e-6d3e-43ce-b27d-7cd3a643d03f

import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
import Theorems.hex_12.hex_d2.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_mtSub_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
variable {B}
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
theorem _root_.solution (hC : PartCompl B) (i : LocT B) : Module.Finite (OOf B i) (MtSub B hC i) :=
  Module.Finite.iff_fg.2 (mtSub_fg hC i)
end Formalism.L2.Fam.NPC.LatticeFinitenessFree
