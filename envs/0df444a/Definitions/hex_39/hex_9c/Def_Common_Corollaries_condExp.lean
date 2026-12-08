-- Prove2me | Definitions.hex_39.hex_9c.Def_Common_Corollaries_condExp
-- name    : Common_Corollaries_condExp
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:31.462079+00:00
-- url     : https://prove2.me/theorems/399c601a-4c9e-5693-834a-b7038f9d7e5b
-- title:
--   Tame conductor exponent at a place
-- statement:
--   Gives 0 if the minimal discriminant order is 0, 1 if some minimal model has $c_4$ not divisible by $v$, and 2 otherwise.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:59 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_cb.hex_6f.Def_Common_Corollaries_minDiscOrd

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2


