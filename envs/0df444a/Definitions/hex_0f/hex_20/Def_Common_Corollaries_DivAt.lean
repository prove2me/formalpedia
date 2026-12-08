-- Prove2me | Definitions.hex_0f.hex_20.Def_Common_Corollaries_DivAt
-- name    : Common_Corollaries_DivAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:20.61105+00:00
-- url     : https://prove2.me/theorems/0f20777a-48e8-50fb-aece-03ec47e80fe4
-- title:
--   Divisibility by a prime power at a place
-- statement:
--   A predicate saying the valuation of $x$ at a place $v$ of a number field is at most $\exp(-n)$, i.e. $x$ is divisible by the $n$-th power of $v$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:47 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))


