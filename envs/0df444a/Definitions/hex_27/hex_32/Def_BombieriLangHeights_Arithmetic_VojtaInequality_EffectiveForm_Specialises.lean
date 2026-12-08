-- Prove2me | Definitions.hex_27.hex_32.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_Specialises
-- name    : BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_Specialises
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:47.343853+00:00
-- url     : https://prove2.me/theorems/27322e60-8102-5a81-af3a-9e1e4081d2f8
-- title:
--   Specialisation of a tuple
-- statement:
--   Holds when every integer polynomial relation satisfied by one tuple is also satisfied by another.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:25

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def Specialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0


