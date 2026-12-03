-- Prove2me | Definitions.hex_37.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PreimageBasicOpenNonempty
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PreimageBasicOpenNonempty
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:46:02.337416+00:00
-- url     : https://prove2.me/theorems/373a8a2f-ccf6-5d13-b28b-ea3429ee98f7
-- title:
--   Preimage Basic Open Nonempty
-- statement:
--   Definitions and structural lemmas for Preimage Basic Open Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PreimageBasicOpenNonempty.lean

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_50.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalZeroOfMemHomogeneousIdeal
import Definitions.hex_11.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealNeTopStatement
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealComponentMemStatement
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_23.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenNonemptyOfNeZeroStatement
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N)
end CrystallineSemistableComparison.Pb


