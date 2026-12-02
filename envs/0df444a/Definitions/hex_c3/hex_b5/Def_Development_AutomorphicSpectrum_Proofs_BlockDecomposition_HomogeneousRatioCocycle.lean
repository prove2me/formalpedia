-- Prove2me | Definitions.hex_c3.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycle
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:44.134535+00:00
-- url     : https://prove2.me/theorems/c3b58041-7fa4-5aaf-9de3-7d9111b63786
-- title:
--   Homogeneous Ratio Cocycle
-- statement:
--   Definitions and structural lemmas for Homogeneous Ratio Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousRatioCocycle.lean

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.ConeYq
end GlobalTheory.CompanionTheory.ConeYq


