-- Prove2me | Definitions.hex_e1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftUnique
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftUnique
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:47:07.847789+00:00
-- url     : https://prove2.me/theorems/e1b2805e-bac6-51c4-885e-9a6583e28817
-- title:
--   Lift Unique
-- statement:
--   Definitions and structural lemmas for Lift Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftUnique.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.ChartBc
section Ring
variable {R R' D : Type} [CommRing R] [CommRing R'] [CommRing D] [Algebra R R'] [Algebra R D]
end Ring
end GlobalTheory.CompanionTheory.ChartBc


