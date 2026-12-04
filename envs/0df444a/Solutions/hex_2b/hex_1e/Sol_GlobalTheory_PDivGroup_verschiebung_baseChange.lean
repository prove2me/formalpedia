-- Prove2me | solution 1 for GlobalTheory.PDivGroup.verschiebung_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:47:22.222049+00:00
-- url     : https://prove2.me/submissions/308bb6cf-f080-41be-8d5d-20955899de99

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_1e.hex_e8.Thm_GlobalTheory_PDivGroup_SemiHom_app_verschiebung
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_3a.hex_75.Thm_GlobalTheory_PDivGroup_frobTwistBaseChange_hom_app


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
variable (h' : (p : S) = 0) {σ : R →+* S} {G' : PDivGroup p S} (s : SemiHom σ G' G)
variable {H : PDivGroup p R}
variable (G) [Algebra R S]
namespace GlobalTheory.PDivGroup
theorem _root_.solution : (frobTwistBaseChange h G h').hom ≫
    baseChangeMap S (verschiebung h G) = verschiebung h' (G.baseChange S) :=
  baseChange_hom_ext fun n a =>
    (frobTwistBaseChange_hom_app h G h' n _).trans ((G.toBase S).app_verschiebung h h' n a)
end GlobalTheory.PDivGroup
