-- Prove2me | Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:29:52.840048+00:00
-- url     : https://prove2.me/theorems/f973bfea-a4ef-4289-9a45-94ed033c0b49
-- title:
--   Exists Unique Joint Top
-- statement:
--   Definitions and structural lemmas for Exists Unique Joint Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
namespace GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
def JointTop (z : Fin k × Fin m → σ) (y : Fin l × Fin m → σ) (κ : Fin m → ℂ) (α : Fin k → ℂ)
    (β : Fin l → ℂ) (P : MvPolynomial σ ℂ) : Prop :=
  (∀ i j, i < j → mixedOp ℂ z y i j P = 0) ∧ (∀ i, mixedOp ℂ z y i i P = κ i • P) ∧
  (∀ c c', c < c' → rowOp ℂ z c c' P = 0) ∧ (∀ c, rowOp ℂ z c c P = α c • P) ∧
  (∀ d d', d < d' → rowOp ℂ y d d' P = 0) ∧ (∀ d, rowOp ℂ y d d P = β d • P) ∧
  ∀ c d, ∑ i, pderiv (z (c, i)) (pderiv (y (d, i)) P) = 0
end GlobalTheory.CompactHarm


