-- Prove2me | solution 1 for GlobalTheory.T.heckeRing_acts_faithfully_on_localisedLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:39:46.242393+00:00
-- url     : https://prove2.me/submissions/f4b44f73-2b94-4046-9a71-b6919747b023

import Mathlib
import Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLattice
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLatticeStatement
import Theorems.hex_38.hex_b6.Thm_Formalism_L2_Fam_NPC_partCompl_of
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_d1.Thm_GlobalTheory_HeckeLocAct_actEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂) (hs : HeckeStd0 B) (hd : FinDimV B), MtLoc B (partCompl_of hs hd) → HeckeIntTw B → SemisimpleTw B → ActEx B (partCompl_of hs hd) := by
  first | exact @GlobalTheory.HeckeLocAct.actEx_of | exact GlobalTheory.HeckeLocAct.actEx_of | (intros; apply GlobalTheory.HeckeLocAct.actEx_of <;> assumption)
end _root_.GlobalTheory.T
