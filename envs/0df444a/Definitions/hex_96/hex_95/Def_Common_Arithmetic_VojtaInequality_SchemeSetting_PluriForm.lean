-- Prove2me | Definitions.hex_96.hex_95.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_PluriForm
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_PluriForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:36.996661+00:00
-- url     : https://prove2.me/theorems/9695a07f-f86c-5bed-a689-d64f824d9924
-- title:
--   Pluriform space
-- statement:
--   The type of $m$-fold tensor powers of the $n$-th exterior power of the Kahler differentials.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:76 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib
import Definitions.hex_7b.hex_13.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_wedgeD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))


