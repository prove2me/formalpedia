-- Prove2me | solution 1 for GlobalTheory.PDivGroup.dualHom_relFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:01.604195+00:00
-- url     : https://prove2.me/submissions/9471e210-679e-4b59-9f50-94277a100ea9

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung
import Theorems.hex_15.hex_eb.Thm_GlobalTheory_PDivGroup_eq_verschiebung_of_relFrob_comp
import Theorems.hex_1f.hex_0c.Thm_GlobalTheory_PDivGroup_dualHom_verschiebung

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
    (frobTwistDual h G).hom ≫ verschiebung h G.dual = dualHom _ _ (relFrob h G) := by
  rw [← Iso.eq_inv_comp]
  refine (eq_verschiebung_of_relFrob_comp h ?_).symm
  rw [← dualHom_verschiebung, Category.assoc, Iso.hom_inv_id_assoc, ← dualHom_comp,
    relFrob_comp_verschiebung, map_smul, dualHom_id]
end GlobalTheory.PDivGroup
