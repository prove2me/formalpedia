-- Prove2me | Definitions.hex_cb.hex_6f.Def_Common_Corollaries_minDiscOrd
-- name    : Common_Corollaries_minDiscOrd
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:39.694581+00:00
-- url     : https://prove2.me/theorems/cb6faa94-89fd-5629-a81d-84a61d372ed2
-- title:
--   Minimal discriminant order at a place
-- statement:
--   The least $n$ such that some integral model at $v$ has discriminant not divisible by $v^{n+1}$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:56 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_57.hex_89.Def_Common_Corollaries_IsModelAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module
section NumberField
variable {F : Type} [Field F] [NumberField F]

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}


