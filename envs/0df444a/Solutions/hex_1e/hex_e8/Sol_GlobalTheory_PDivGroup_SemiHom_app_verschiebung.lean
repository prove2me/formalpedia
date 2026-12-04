-- Prove2me | solution 1 for GlobalTheory.PDivGroup.SemiHom.app_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:35:31.403463+00:00
-- url     : https://prove2.me/submissions/51979563-ffde-4ac1-a249-56a88bfdb66e

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_58.hex_4c.Thm_GlobalTheory_PDivGroup_prime_smul_id_app
import Theorems.hex_d0.hex_d2.Thm_GlobalTheory_PDivGroup_relFrob_app_verschiebung_app
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob
import Theorems.hex_26.hex_ac.Thm_GlobalTheory_PDivGroup_SemiHom_app_relFrob
import Theorems.hex_82.hex_dc.Thm_GlobalTheory_PDivGroup_Test_mulP_injective
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_PDiv_SemiBialgHom_map_mulBy
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_PDiv_map_mulBy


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
namespace GlobalTheory.PDivGroup
namespace SemiHom
theorem _root_.solution (n : ℕ) (a : G.A n) :
    (s.frobTwist h h').app n ((verschiebung h G).app n a) =
      (verschiebung h' G').app n (s.app n a) := by
  refine Test.mulP_injective (PDivGroup.frobTwist h' G') n ?_
  obtain ⟨b, rfl⟩ := G.res_surjective n a
  rw [← PDivGroup.res_app, ← SemiHom.res_app, ← SemiHom.res_app, ← PDivGroup.res_app, mulP_res,
    mulP_res, ← map_mulBy,
    ← SemiBialgHom.map_mulBy (s.app _), ← relFrob_app_verschiebung_app h, s.app_relFrob h h',
    ← prime_smul_id_app, ← verschiebung_comp_relFrob]
  rfl
end SemiHom
end GlobalTheory.PDivGroup
