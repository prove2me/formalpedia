-- Prove2me | Definitions.hex_43.hex_c9.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:51.405833+00:00
-- url     : https://prove2.me/theorems/43c9594e-e715-583c-b7fa-1e91b292ba79
-- title:
--   General type function field
-- statement:
--   Holds when the field has transcendence degree $n$ and carries $n+1$ pluriforms with independent ratios, regular on every divisorial valuation ring.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:94 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib
import Definitions.hex_32.hex_99.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_HasTrdeg
import Definitions.hex_18.hex_23.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IndependentRatios
import Definitions.hex_e7.hex_0f.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsDivisorial
import Definitions.hex_f4.hex_d2.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsRegularOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)


