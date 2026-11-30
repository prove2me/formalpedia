-- Prove2me | Definitions.hex_9b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:43.104912+00:00
-- url     : https://prove2.me/theorems/9b0ed672-d9d1-5384-bcc2-76c15bbd85a3
-- title:
--   Alg Equiv Matrix Glue Crt
-- statement:
--   Definitions and structural lemmas for Alg Equiv Matrix Glue Crt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgEquivMatrixGlueCrt.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
namespace GlobalTheory
noncomputable def crtAlgEquiv (A : Type) [CommRing A] (ι : Type) [Fintype ι] (I : ι → Ideal A)
    (hI : Pairwise (IsCoprime on I)) (hbot : ⨅ i, I i = ⊥) : A ≃ₐ[A] (Π i, A ⧸ I i) :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.quotientBot A).symm.trans
    ((Ideal.quotEquivOfEq hbot.symm).trans (Ideal.quotientInfRingEquivPiQuotient I hI)))
    (fun x => by ext i; rfl)
end GlobalTheory


