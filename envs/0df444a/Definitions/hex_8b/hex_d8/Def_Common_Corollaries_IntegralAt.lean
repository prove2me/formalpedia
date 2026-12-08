-- Prove2me | Definitions.hex_8b.hex_d8.Def_Common_Corollaries_IntegralAt
-- name    : Common_Corollaries_IntegralAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:03.372382+00:00
-- url     : https://prove2.me/theorems/8bd8b8e6-5608-5a93-8fd1-2dd00c9a64d9
-- title:
--   Integral Weierstrass model at a place
-- statement:
--   A predicate saying all of $a_1,a_2,a_3,a_4,a_6$ are integral at the place $v$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:50 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_0f.hex_20.Def_Common_Corollaries_DivAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0


