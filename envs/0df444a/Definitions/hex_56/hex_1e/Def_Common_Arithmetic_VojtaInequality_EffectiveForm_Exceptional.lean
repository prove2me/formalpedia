-- Prove2me | Definitions.hex_56.hex_1e.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Exceptional
-- name    : Common_Arithmetic_VojtaInequality_EffectiveForm_Exceptional
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:38.98401+00:00
-- url     : https://prove2.me/theorems/561e47db-e1c6-587f-98f3-6fdb356b5861
-- title:
--   Exceptional tuple
-- statement:
--   A predicate saying a tuple is a root of some nonzero integer polynomial of bounded size $e$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:16 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean, EffectiveFaltingsCosets.lean, VojtaConjecture.lean)

import Mathlib
import Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0


