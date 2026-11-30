-- Prove2me | Definitions.hex_ed.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:11.038291+00:00
-- url     : https://prove2.me/theorems/ed5e5102-8e16-4a9e-a199-8fa62bb604c2
-- title:
--   Sl2 Central Extension Commutator Sq
-- statement:
--   Definitions and structural lemmas for Sl2 Central Extension Commutator Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Sl2CentralExtensionCommutatorSq.lean

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
namespace GlobalTheory.SLTwoCentral
noncomputable def red (p a : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ (a + 1))) →*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero a)) (ZMod p))
end GlobalTheory.SLTwoCentral
namespace GlobalTheory
end GlobalTheory


