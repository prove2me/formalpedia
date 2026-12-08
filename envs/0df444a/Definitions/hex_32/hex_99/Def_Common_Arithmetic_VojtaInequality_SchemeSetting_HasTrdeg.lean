-- Prove2me | Definitions.hex_32.hex_99.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_HasTrdeg
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_HasTrdeg
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:46.617214+00:00
-- url     : https://prove2.me/theorems/32997128-42c6-5102-9332-b35545d5f8f1
-- title:
--   Transcendence degree at least n
-- statement:
--   A predicate that there is a transcendence basis of size $n$ for $K$ over $k$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:84 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s


