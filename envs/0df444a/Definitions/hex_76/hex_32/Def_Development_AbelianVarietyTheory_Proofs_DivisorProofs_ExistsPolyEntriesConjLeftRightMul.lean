-- Prove2me | Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:06.01345+00:00
-- url     : https://prove2.me/theorems/76323109-ae8f-4d39-95aa-5f6f9f7f8c37
-- title:
--   Exists Poly Entries Conj Left Right Mul
-- statement:
--   Definitions and structural lemmas for Exists Poly Entries Conj Left Right Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace GlobalTheory.PolyEntryMul
def subst {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ
  | Sum.inl z => ∑ k : Fin n, ∑ l : Fin n, C (a z.1 k * b l z.2) * X (Sum.inl (k, l))
  | Sum.inr z => ∑ k : Fin n, ∑ l : Fin n, C (star (a z.1 k * b l z.2)) * X (Sum.inr (k, l))
end GlobalTheory.PolyEntryMul


