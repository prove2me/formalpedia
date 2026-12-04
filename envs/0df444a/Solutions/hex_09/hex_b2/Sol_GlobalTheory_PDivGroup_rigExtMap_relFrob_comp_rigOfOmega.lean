-- Prove2me | solution 1 for GlobalTheory.PDivGroup.rigExtMap_relFrob_comp_rigOfOmega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:32:07.764169+00:00
-- url     : https://prove2.me/submissions/8ad47fd4-bd79-4541-a13b-339149439a2d

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_2e.hex_6f.Thm_GlobalTheory_PDivGroup_omegaMap_relFrob
import Theorems.hex_02.hex_ae.Thm_GlobalTheory_PDivGroup_rigExtMap_rigOfOmega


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
    rigExtMap (relFrob h G) ∘ₗ (frobTwist h G).rigOfOmega = 0 :=
  LinearMap.ext fun w => by
    rw [LinearMap.comp_apply, rigExtMap_rigOfOmega, omegaMap_relFrob, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
end GlobalTheory.PDivGroup
