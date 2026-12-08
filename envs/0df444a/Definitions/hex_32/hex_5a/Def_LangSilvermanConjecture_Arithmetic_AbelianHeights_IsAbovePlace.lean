-- Prove2me | Definitions.hex_32.hex_5a.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_IsAbovePlace
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_IsAbovePlace
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:03.477541+00:00
-- url     : https://prove2.me/theorems/325ac292-ed2e-57bf-add7-cb74b88d4767
-- title:
--   Place lying above another place
-- statement:
--   A predicate on finite places $w$ of $L$ and $w'$ of $L'$ that holds when an element of $L$ is in the maximal ideal at $w'$ exactly when it is at $w$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:42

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

def IsAbovePlace {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1


