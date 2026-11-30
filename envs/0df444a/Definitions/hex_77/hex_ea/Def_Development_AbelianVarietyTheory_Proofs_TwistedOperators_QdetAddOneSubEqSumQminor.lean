-- Prove2me | Definitions.hex_77.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminor
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminor
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T06:15:16.38468+00:00
-- url     : https://prove2.me/theorems/77ead787-1caa-49d1-885a-418aea461db5
-- title:
--   Qdet Add One Sub Eq Sum Qminor
-- statement:
--   Definitions and structural lemmas for Qdet Add One Sub Eq Sum Qminor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QdetAddOneSubEqSumQminor.lean

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset
namespace GlobalTheory.CapelliDiff
def extAt {m : ℕ} (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.ofSubtype ((finSuccAboveEquiv k).permCongr τ)
end GlobalTheory.CapelliDiff


