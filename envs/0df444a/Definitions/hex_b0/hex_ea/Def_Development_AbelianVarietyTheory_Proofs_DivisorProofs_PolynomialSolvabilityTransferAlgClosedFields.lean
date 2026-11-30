-- Prove2me | Definitions.hex_b0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFields
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFields
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:25.211131+00:00
-- url     : https://prove2.me/theorems/b0eaf095-da4b-4cce-afe4-7b65f4cb8fb8
-- title:
--   Polynomial Solvability Transfer Alg Closed Fields
-- statement:
--   Definitions and structural lemmas for Polynomial Solvability Transfer Alg Closed Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSolvabilityTransferAlgClosedFields.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
namespace GlobalTheory.PointTransfer
noncomputable def partialEval {F A σ τ : Type} [CommRing F] [CommRing A] [Algebra F A] (u : σ → A) :
    MvPolynomial (σ ⊕ τ) F →ₐ[F] MvPolynomial τ A :=
  aeval (Sum.elim (fun s => C (u s)) X)
end GlobalTheory.PointTransfer


