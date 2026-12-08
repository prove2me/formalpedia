-- Prove2me | Definitions.hex_08.hex_43.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_normalizedLogAbs
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_normalizedLogAbs
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:01.476371+00:00
-- url     : https://prove2.me/theorems/084339b5-eebd-5476-9e64-dae73b31157e
-- title:
--   Normalized logarithm of absolute value
-- statement:
--   A real number attached to places $w$ below $w'$ and an element $c$ of $L'$, given by the order of $c$ at $w'$ rescaled to the normalization of $w$ and multiplied by the log of the norm of $w$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:46

import Mathlib
import Definitions.hex_c5.hex_7f.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_placeOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open NumberField Height Module IsDedekindDomain MvPolynomial
variable {g : ℕ}

def normalizedLogAbs {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (c : L') : ℝ :=
  -((placeOrder w' c : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /
      placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *
    Real.log (Ideal.absNorm w.asIdeal)


