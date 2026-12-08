-- Prove2me | Definitions.hex_28.hex_e2.Def_SzpiroConjecture_Corollaries_ConductorCount_conductorExponent
-- name    : SzpiroConjecture_Corollaries_ConductorCount_conductorExponent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:49.229491+00:00
-- url     : https://prove2.me/theorems/28e21621-f571-5c7b-bf6b-6fe20109919b
-- title:
--   Conductor exponent at a prime
-- statement:
--   The least element of the set of candidate conductor exponent values for a curve over $\mathbb{Q}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:155

import Mathlib
import Definitions.hex_ac.hex_82.Def_SzpiroConjecture_Corollaries_ConductorCount_oggValues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)


