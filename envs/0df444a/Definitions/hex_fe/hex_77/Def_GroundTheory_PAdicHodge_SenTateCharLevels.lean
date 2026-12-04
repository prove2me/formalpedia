-- Prove2me | Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
-- name    : GroundTheory_PAdicHodge_SenTateCharLevels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:31.518489+00:00
-- url     : https://prove2.me/theorems/fe77c5ec-fc4a-50f5-9365-b07d4c04bec5
-- title:
--   Sen Tate Char Levels
-- statement:
--   Definitions and structural lemmas for Sen Tate Char Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
instance valuativeExtension_charTower (k : ℕ) : ValuativeExtension K (charTower η k) :=
  GroundTheory.LocalField.intermediateField_valuativeExtension_left _
variable (K η) in

def artinLevel (n : ℕ) : ℕ := sInf {k | ¬ artinImage K η n ≤ unitsOneAdd p (k + 1)}
end SenTateChar
end GroundTheory.PAdicHodge


