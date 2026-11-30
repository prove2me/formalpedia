-- Prove2me | Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:56:57.481284+00:00
-- url     : https://prove2.me/theorems/31eeb5e0-7ae2-4d6c-8549-bc499e33f4d2
-- title:
--   Lintegral Equivariant Left Invariant
-- statement:
--   Definitions and structural lemmas for Lintegral Equivariant Left Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}
def iK (ε : Fin n → Bool) : KG ε →* GC ε where
  toFun k := ⟨k.1.1, k.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def jB (ε : Fin n → Bool) : BC ε →* GC ε := Subgroup.inclusion fun _ h => h.1
end GlobalTheory.IwaInt


