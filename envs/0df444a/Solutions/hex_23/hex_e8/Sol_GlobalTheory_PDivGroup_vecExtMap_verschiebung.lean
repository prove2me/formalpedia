-- Prove2me | solution 1 for GlobalTheory.PDivGroup.vecExtMap_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:01.156134+00:00
-- url     : https://prove2.me/submissions/6289428a-8efe-4b6e-8fb2-a01e57c2c7ac

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_7d.hex_61.Thm_GlobalTheory_PDivGroup_verschiebung_app_eq_zero
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_PDivGroup_extChar_vecExtMap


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
theorem _root_.solution : vecExtMap (verschiebung h G) = 0 :=
  LinearMap.ext fun x => ((frobTwist h G).extChar_bijective h).1 (Subtype.ext (by
    rw [extChar_vecExtMap h, verschiebung_app_eq_zero h G 1 (G.extChar h x).2, LinearMap.zero_apply,
      map_zero]
    rfl))
end GlobalTheory.PDivGroup
