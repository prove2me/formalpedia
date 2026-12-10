-- Prove2me | solution 1 for GlobalTheory.PDivGroup.absFrob_rig_rigOfOmega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:18:40.849593+00:00
-- url     : https://prove2.me/submissions/e5bcfe3b-96d7-4b84-9999-22d6dec29d9b

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
import Theorems.hex_14.hex_fb.Thm_GlobalTheory_PDivGroup_SemiHom_rig_rigOfOmega
import Theorems.hex_09.hex_b2.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_rigOfOmega
import Theorems.hex_08.hex_21.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_rig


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
open CategoryTheory TensorProduct IsLocalRing
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable (h : (p : R) = 0) (G : PDivGroup p R)
namespace GlobalTheory.PDivGroup
theorem _root_.solution (w : G.omega) : (absFrob h G).rig (G.rigOfOmega w) = 0 := by
  rw [← rigExtMap_relFrob_rig, SemiHom.rig_rigOfOmega]
  exact LinearMap.congr_fun (rigExtMap_relFrob_comp_rigOfOmega h G) _
end GlobalTheory.PDivGroup
