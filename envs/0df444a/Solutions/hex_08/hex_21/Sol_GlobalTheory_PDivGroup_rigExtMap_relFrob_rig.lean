-- Prove2me | solution 1 for GlobalTheory.PDivGroup.rigExtMap_relFrob_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:25.691187+00:00
-- url     : https://prove2.me/submissions/70afe9cb-af38-4435-94d9-c457620f8a73

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_7e.hex_64.Thm_GlobalTheory_PDivGroup_SemiHom_rig_rig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)
namespace GlobalTheory.PDivGroup
theorem _root_.solution (x : G.RigExt) :
    rigExtMap (relFrob h G) ((frobProj h G).rig x) = (absFrob h G).rig x := by
  rw [← SemiHom.ofHom_rig]
  exact (frobProj h G).rig_rig _ _
    (fun n a => (absFrob_app h G n a).trans (relFrob_app_frobProj h n a).symm) x
end GlobalTheory.PDivGroup
