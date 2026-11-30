-- Prove2me | Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:09:55.23093+00:00
-- url     : https://prove2.me/theorems/b2fad4c5-172d-44d6-8ad4-e906ada38c69
-- title:
--   Ne Zero On Hyperplane Of Eventually Ne Zero
-- statement:
--   Definitions and structural lemmas for Ne Zero On Hyperplane Of Eventually Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace GlobalTheory
section
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
end
end GlobalTheory


