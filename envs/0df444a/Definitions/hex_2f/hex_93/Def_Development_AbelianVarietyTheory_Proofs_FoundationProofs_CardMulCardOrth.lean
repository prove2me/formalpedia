-- Prove2me | Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:22:09.941588+00:00
-- url     : https://prove2.me/theorems/2f934681-08ce-5703-80b1-2516da92ead3
-- title:
--   Card Mul Card Orth
-- statement:
--   Definitions and structural lemmas for Card Mul Card Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMulCardOrth.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
namespace GlobalTheory.HermGauss
section
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}
end
def IsHerm {R : Type} [CommRing R] (σ : R →+* R) {M : Type} [AddCommGroup M] [Module R M]
    (φ : M → ℂ) (β : M → M → ℂ) : Prop :=
  (∀ x, φ x ≠ 0) ∧ (∀ x y, φ (x + y) = φ x * φ y * β x y) ∧ (∀ x x' y, β (x + x') y = β x y * β x' y) ∧
    (∀ (a : R) x y, β (a • x) y = β x (σ a • y)) ∧ (∀ x, (∀ y, β x y = 1) → x = 0) ∧
    (∀ x, ∃ χ : R → ℂ, (∀ a b, χ (a + b) = χ a * χ b) ∧ ∀ a, φ (a • x) = χ (a * σ a))
section
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}
end
section
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}
end
end GlobalTheory.HermGauss


