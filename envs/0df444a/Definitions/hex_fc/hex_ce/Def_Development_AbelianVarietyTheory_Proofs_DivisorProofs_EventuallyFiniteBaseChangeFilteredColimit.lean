-- Prove2me | Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:46:24.851264+00:00
-- url     : https://prove2.me/theorems/fccee8e9-ace3-514a-aaac-11d472b5e86a
-- title:
--   Eventually Finite Base Change Filtered Colimit
-- statement:
--   Definitions and structural lemmas for Eventually Finite Base Change Filtered Colimit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
namespace GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
def bcPres {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A) :
    MvPolynomial (Fin n) S →ₐ[S] S ⊗[R] A :=
  aeval (fun i => (1 : S) ⊗ₜ[R] φ (X i))
end GlobalTheory.FiniteColim
namespace GlobalTheory.FiniteColim
open MvPolynomial
end GlobalTheory.FiniteColim
namespace GlobalTheory.FiniteColim
open MvPolynomial
end GlobalTheory.FiniteColim


