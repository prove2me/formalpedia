-- Prove2me | Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded
-- name    : Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:46.617486+00:00
-- url     : https://prove2.me/theorems/25b7d479-527d-5abc-bb03-98e5547cfc82
-- title:
--   Bounded integer polynomial
-- statement:
--   A predicate on an integer polynomial: total degree at most $g$ and sum of absolute values of coefficients at most $2^g$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:13 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean, EffectiveFaltingsCosets.lean, VojtaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g


