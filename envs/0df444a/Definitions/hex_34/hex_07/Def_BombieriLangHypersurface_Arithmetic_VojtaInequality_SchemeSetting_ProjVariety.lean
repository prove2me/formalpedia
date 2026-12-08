-- Prove2me | Definitions.hex_34.hex_07.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:18.422484+00:00
-- url     : https://prove2.me/theorems/3407feb3-4004-5a55-894f-8e8ebf248b8d
-- title:
--   Projective variety given by a homogeneous prime ideal
-- statement:
--   A projective variety over a field $k$ in $\mathbb{P}^M$, given by a homogeneous prime ideal of the polynomial ring that does not contain all variables.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:31

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal
attribute [instance] _root_.BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.isPrime


