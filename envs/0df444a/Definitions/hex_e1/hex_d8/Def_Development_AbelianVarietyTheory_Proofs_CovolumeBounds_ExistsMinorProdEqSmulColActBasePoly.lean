-- Prove2me | Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:32:28.990218+00:00
-- url     : https://prove2.me/theorems/e1d89b1e-3aa0-4d92-866c-ce93bea1a335
-- title:
--   Exists Minor Prod Eq Smul Col Act Base Poly
-- statement:
--   Definitions and structural lemmas for Exists Minor Prod Eq Smul Col Act Base Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
namespace GlobalTheory.Harm
section LinearAlgebra
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]
end LinearAlgebra
section Transitive
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
variable [DecidableEq κ]
end Transitive
section Flag
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]
end Flag
section Span
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
end Span
end GlobalTheory.Harm


