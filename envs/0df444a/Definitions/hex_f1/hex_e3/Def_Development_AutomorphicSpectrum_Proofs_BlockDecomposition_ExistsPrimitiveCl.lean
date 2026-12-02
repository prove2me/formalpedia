-- Prove2me | Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:43:23.040741+00:00
-- url     : https://prove2.me/theorems/f1e38ae5-964a-5b80-966a-ac6a7b2aae18
-- title:
--   Exists Primitive Cl
-- statement:
--   Definitions and structural lemmas for Exists Primitive Cl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveCl.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.RootsC
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.CompanionTheory.RootsC


