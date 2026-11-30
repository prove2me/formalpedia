-- Prove2me | Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecomp
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecomp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:05:16.731434+00:00
-- url     : https://prove2.me/theorems/e0c656e1-0179-530c-931f-714f7330c069
-- title:
--   Breuil Kisin Lpow Eisenstein Pow Twisted Decomp
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Lpow Eisenstein Pow Twisted Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinLpowEisensteinPowTwistedDecomp.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinZetaFineBoundSecondBasisStatement
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BK
open PowerSeries
section Helpers
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {a : ℕ} {ι : Type}
end Helpers
end GlobalTheory.BK


