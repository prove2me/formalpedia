-- Prove2me | Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:30.452417+00:00
-- url     : https://prove2.me/theorems/e852e948-04eb-4456-9801-eb525cf0ab13
-- title:
--   Divided Power Filtration
-- statement:
--   Definitions and structural lemmas for Divided Power Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
namespace GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
def dpFil (δ : DividedPowers J) (m : ℕ) : Ideal B :=
  Ideal.span {x | ∃ l : List (ℕ × B), (∀ p ∈ l, p.2 ∈ J) ∧ m ≤ (l.map Prod.fst).sum ∧
    x = (l.map fun p ↦ δ.dpow p.1 p.2).prod}
variable (δ : DividedPowers J)
variable {δ}
end GlobalTheory.Cris.ExpBij


