-- Prove2me | Definitions.hex_e7.hex_0f.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsDivisorial
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_IsDivisorial
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:47.048727+00:00
-- url     : https://prove2.me/theorems/e70fdbff-70b5-505d-8ba0-bd1c0be13b9f
-- title:
--   Divisorial valuation ring
-- statement:
--   A predicate on a valuation subring of $K$ containing $k$, proper, and given by a valuation trivial on nonzero polynomials in $n-1$ elements.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:87 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1


