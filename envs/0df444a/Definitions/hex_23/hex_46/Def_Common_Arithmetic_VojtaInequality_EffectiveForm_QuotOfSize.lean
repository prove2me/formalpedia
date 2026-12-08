-- Prove2me | Definitions.hex_23.hex_46.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_QuotOfSize
-- name    : Common_Arithmetic_VojtaInequality_EffectiveForm_QuotOfSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:39.263855+00:00
-- url     : https://prove2.me/theorems/23461a11-70ac-5f1d-b8b6-8b7127ff22f5
-- title:
--   Quotient of given size
-- statement:
--   Holds when $x$ equals $a/b$ for integer polynomials $a$, $b$ of size at most $g$ evaluated at a tuple, with $b$ nonzero.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:22 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib
import Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a


