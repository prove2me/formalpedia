-- Prove2me | Definitions.hex_32.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualSumLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualSumLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:26:05.706825+00:00
-- url     : https://prove2.me/theorems/322033af-1133-4a4e-8e8a-c6cd0c3e1e5c
-- title:
--   Self Dual Sum Le
-- statement:
--   Definitions and structural lemmas for Self Dual Sum Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualSumLe.lean

import Mathlib
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
namespace GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
end GlobalTheory.HermNbr


