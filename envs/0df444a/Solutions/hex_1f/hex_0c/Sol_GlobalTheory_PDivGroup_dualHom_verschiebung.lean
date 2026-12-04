-- Prove2me | solution 1 for GlobalTheory.PDivGroup.dualHom_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:37:16.897246+00:00
-- url     : https://prove2.me/submissions/6959c19a-20fe-43e9-aeae-dd635890d83b

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_PDivGroup_frobTwistDual_verschiebung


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
theorem _root_.solution :
    dualHom _ _ (verschiebung h G) ≫ (frobTwistDual h G).hom = relFrob h G.dual :=
  frobTwist_hom_ext h fun n χ => (CartierDual.ext_apply fun a =>
    frobTwistDual_verschiebung h n χ a).trans (relFrob_app_frobProj h (G := G.dual) n χ).symm
end GlobalTheory.PDivGroup
