-- Prove2me | Definitions.hex_8c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedLattice
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:15:48.449846+00:00
-- url     : https://prove2.me/theorems/8cb8f4ae-2b73-53cb-913a-11e7bef21d3f
-- title:
--   Phi Mem Inverted Lattice
-- statement:
--   Definitions and structural lemmas for Phi Mem Inverted Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiMemInvertedLattice.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
namespace GlobalTheory.BK
namespace PhiMod
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NeZero a]
end PhiMod
end GlobalTheory.BK


