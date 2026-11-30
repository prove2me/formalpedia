-- Prove2me | Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:45:52.677621+00:00
-- url     : https://prove2.me/theorems/dcedb178-2e39-407c-8854-ea4fe2143f01
-- title:
--   Has Flag Depth At Least Of Free Entries Vanish
-- statement:
--   Definitions and structural lemmas for Has Flag Depth At Least Of Free Entries Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
namespace GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}
def mir (k r : ℕ) (i : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) :=
  if i.val < r ∨ r + k < i.val then ⟨2 * r + k - i.val, by omega⟩ else i
def sg (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ := if i.val = r + k then -1 else 1
end GlobalTheory.SnMass.VolN.DepCoords
namespace GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN


