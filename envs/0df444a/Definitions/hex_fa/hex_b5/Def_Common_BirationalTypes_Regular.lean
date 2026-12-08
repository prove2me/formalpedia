-- Prove2me | Definitions.hex_fa.hex_b5.Def_Common_BirationalTypes_Regular
-- name    : Common_BirationalTypes_Regular
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:10.821736+00:00
-- url     : https://prove2.me/theorems/fab5efd6-c031-5d0c-bb59-2296e3f84511
-- title:
--   Regular function with respect to derivations
-- statement:
--   A predicate that an element of a field is regular for a family of derivations and exponent $m$: at every discrete valuation ring containing the base field, it equals an element times a Jacobian determinant to the power $m$.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:73 (identical copy shared by ShafarevichVarieties.lean, UniformBombieriLang.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace BirationalTypes
open MvPolynomial
section forms
variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m


