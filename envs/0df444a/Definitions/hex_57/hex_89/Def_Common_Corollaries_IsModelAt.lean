-- Prove2me | Definitions.hex_57.hex_89.Def_Common_Corollaries_IsModelAt
-- name    : Common_Corollaries_IsModelAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:15.351766+00:00
-- url     : https://prove2.me/theorems/5789840f-8ffa-5e66-8fe6-0ea1a88f6979
-- title:
--   Local model of a Weierstrass curve
-- statement:
--   A predicate saying $W'$ is isomorphic to $W$ by a change of variables and is integral at the place $v$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:53 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_8b.hex_d8.Def_Common_Corollaries_IntegralAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'


