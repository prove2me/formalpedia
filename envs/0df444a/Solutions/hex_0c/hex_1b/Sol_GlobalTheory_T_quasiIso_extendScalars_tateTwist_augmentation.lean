-- Prove2me | solution 1 for GlobalTheory.T.quasiIso_extendScalars_tateTwist_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:30:12.656134+00:00
-- url     : https://prove2.me/submissions/62b1e9e6-f0f0-42f5-b5df-03d327dc3f86

import Mathlib
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsTateTwistAugmentation
import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_fc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsTateTwistAugmentationStatement
import Theorems.hex_71.hex_09.Thm_GlobalTheory_EtC_ExtQis_quasiIso_extAug


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Q q : ℕ) [NeZero Q] (hq : q ∣ Q) (i : ℤ), QuasiIso (extAug (ZMod.castHom hq (ZMod q)) (tw Q i)) := by
  first | exact @GlobalTheory.EtC.ExtQis.quasiIso_extAug | exact GlobalTheory.EtC.ExtQis.quasiIso_extAug | (intros; apply GlobalTheory.EtC.ExtQis.quasiIso_extAug <;> assumption)
end _root_.GlobalTheory.T
