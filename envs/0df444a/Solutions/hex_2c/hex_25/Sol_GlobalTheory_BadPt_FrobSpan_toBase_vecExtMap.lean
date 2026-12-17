-- Prove2me | solution 1 for GlobalTheory.BadPt.FrobSpan.toBase_vecExtMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:22.677652+00:00
-- url     : https://prove2.me/submissions/f1574d13-d24c-48fc-adf8-b3956c42efcc

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturationStatement
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveFieldStatement
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtension
import Theorems.hex_37.hex_07.Thm_GlobalTheory_PDivGroup_SemiHom_rigToExt_rig
import Theorems.hex_9f.hex_d9.Thm_GlobalTheory_PDivGroup_SemiHom_rig_naturality
import Theorems.hex_a4.hex_d2.Thm_GlobalTheory_PDivGroup_rigToExt_rigExtMap
import Theorems.hex_c9.hex_13.Thm_GlobalTheory_PDivGroup_rigToExt_surjective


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
open CategoryTheory TensorProduct GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.FrobSpan
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] {G H L : PDivGroup p R}
variable [Algebra R S]
namespace GlobalTheory.BadPt.FrobSpan
theorem _root_.solution (f : G ⟶ H) (x : H.VecExt) : (G.toBase S).vecExt (vecExtMap f x) =
    vecExtMap (PDivGroup.baseChangeMap S f) ((H.toBase S).vecExt x) := by
  obtain ⟨y, rfl⟩ := H.rigToExt_surjective x
  rw [← rigToExt_rigExtMap, ← SemiHom.rigToExt_rig, ← SemiHom.rigToExt_rig, ← rigToExt_rigExtMap,
    SemiHom.rig_naturality _ (H.toBase S) f (PDivGroup.baseChangeMap S f) fun _ _ => rfl]
end GlobalTheory.BadPt.FrobSpan
