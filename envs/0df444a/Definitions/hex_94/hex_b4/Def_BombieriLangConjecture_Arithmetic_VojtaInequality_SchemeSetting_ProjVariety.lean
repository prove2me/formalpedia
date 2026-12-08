-- Prove2me | Definitions.hex_94.hex_b4.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:17.603484+00:00
-- url     : https://prove2.me/theorems/94b4b9bf-5dae-50a9-bdbd-431034fc2354
-- title:
--   Projective variety given by a homogeneous prime ideal
-- statement:
--   A projective variety over a field $k$ in $\mathbb{P}^M$, given by a homogeneous prime ideal of the polynomial ring that does not contain all variables.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:31

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal
attribute [instance] _root_.BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.isPrime


