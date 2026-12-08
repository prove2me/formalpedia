-- Prove2me | Definitions.hex_b2.hex_cb.Def_Common_Arithmetic_AbelianHeights_Neron_IsSmoothPlace
-- name    : Common_Arithmetic_AbelianHeights_Neron_IsSmoothPlace
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.280993+00:00
-- url     : https://prove2.me/theorems/b2cbfb44-a115-5a46-9c78-c6be25d8c454
-- title:
--   Smooth place
-- statement:
--   A predicate on a subalgebra of a field over the ring of integers. It holds when the subalgebra is valuation-like, essentially of finite type and formally smooth.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:157 (identical copy shared by HeightConjecture.lean, LangSilvermanConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
section Forms
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def IsSmoothPlace (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O


