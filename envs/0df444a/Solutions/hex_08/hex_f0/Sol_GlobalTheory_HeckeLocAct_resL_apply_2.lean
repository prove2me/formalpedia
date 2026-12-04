-- Prove2me | solution 2 for GlobalTheory.HeckeLocAct.resL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:26.61759+00:00
-- url     : https://prove2.me/submissions/d35d1a8f-08ce-4dc8-aa91-f52944d82a71

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLattice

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
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocAct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂}
namespace GlobalTheory.HeckeLocAct
theorem _root_.solution (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) (t : hAlg B i)
    (m : MtSub B hC i) : (((resL hss hI hC i t m : MtSub B hC i) : partOf B i) : B.V (jOf B i) (wOf B i)) =
      (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) ((m : partOf B i) : B.V (jOf B i) (wOf B i)) := rfl
end GlobalTheory.HeckeLocAct
