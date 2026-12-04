-- Prove2me | Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- name    : Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:58:20.568847+00:00
-- url     : https://prove2.me/theorems/f5e48776-a2ce-5c0a-994d-a34ea3c19253
-- title:
--   Fock Norm Substitution Bound
-- statement:
--   Definitions and structural lemmas for Fock Norm Substitution Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
section General
variable {σ : Type}
variable [DecidableEq σ]
end General
section Block
variable {ι : Type} [Fintype ι] {n : ℕ}
def blkE (τ : ι) (F : MvPolynomial (ι × Fin n × Fin n) ℂ) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  ∑ a, ∑ t, X (τ, a, t) * pderiv (τ, a, t) F
def BlockHomogeneous (F : MvPolynomial (ι × Fin n × Fin n) ℂ) (d : ι → ℕ) : Prop :=
  ∀ m, coeff m F ≠ 0 → ∀ τ, ∑ a, ∑ s, m (τ, a, s) = d τ
end Block
end Formalism.L2.Col


