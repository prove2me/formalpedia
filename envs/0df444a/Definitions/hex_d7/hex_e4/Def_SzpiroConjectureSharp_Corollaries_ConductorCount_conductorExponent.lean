-- Prove2me | Definitions.hex_d7.hex_e4.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_conductorExponent
-- name    : SzpiroConjectureSharp_Corollaries_ConductorCount_conductorExponent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:36.512275+00:00
-- url     : https://prove2.me/theorems/d7e4d86c-027d-5632-84fd-ab5a63d7bd6e
-- title:
--   Conductor exponent at a prime (sharp version)
-- statement:
--   The least element of the set of candidate conductor exponent values for a curve over $\mathbb{Q}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:196

import Mathlib
import Definitions.hex_a1.hex_f3.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_oggValues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)


