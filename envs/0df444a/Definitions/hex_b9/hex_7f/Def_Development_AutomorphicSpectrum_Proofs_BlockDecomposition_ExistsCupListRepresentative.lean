-- Prove2me | Definitions.hex_b9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCupListRepresentative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCupListRepresentative
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:20:44.423856+00:00
-- url     : https://prove2.me/theorems/b97f65cf-8257-5411-a909-f4604ff0ec70
-- title:
--   Exists Cup List Representative
-- statement:
--   Definitions and structural lemmas for Exists Cup List Representative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCupListRepresentative.lean

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
namespace GlobalTheory.CompanionTheory.ConeRepCup
open GlobalTheory.CompanionTheory.CupRep
end GlobalTheory.CompanionTheory.ConeRepCup


