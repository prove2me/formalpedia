-- Prove2me | Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:31:14.177583+00:00
-- url     : https://prove2.me/theorems/8e24cd16-0726-438f-8deb-736521b99a06
-- title:
--   Exists Nonzero Zero Form Polynomial Is Alg Closed
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Zero Form Polynomial Is Alg Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory
namespace TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]
def CoeffHom (e : ℕ) (p : (MvPolynomial σ k)[X]) : Prop := ∀ j, (p.coeff j).IsHomogeneous e
end TsenCount
end GlobalTheory


