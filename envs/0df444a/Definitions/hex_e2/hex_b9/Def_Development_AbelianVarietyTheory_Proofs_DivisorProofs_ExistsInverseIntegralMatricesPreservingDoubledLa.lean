-- Prove2me | Definitions.hex_e2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseIntegralMatricesPreservingDoubledLa
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseIntegralMatricesPreservingDoubledLa
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:08:04.442226+00:00
-- url     : https://prove2.me/theorems/e2b9c525-b25f-5021-ae79-44ea8b501da9
-- title:
--   Exists Inverse Integral Matrices Preserving Doubled La
-- statement:
--   Definitions and structural lemmas for Exists Inverse Integral Matrices Preserving Doubled La, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseIntegralMatricesPreservingDoubledLa.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
namespace GlobalTheory.LatticeStab
variable {A O : Type} [CommRing A] [CommRing O] (ι : O →ₙ+* A) {n : ℕ}
end GlobalTheory.LatticeStab


