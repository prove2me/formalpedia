-- Prove2me | Definitions.hex_97.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_NcardBiUnionLe
-- name    : Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_NcardBiUnionLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:41:33.829242+00:00
-- url     : https://prove2.me/theorems/972bbccd-19e2-56fb-a48a-1719e610b714
-- title:
--   Ncard Bi Union Le
-- statement:
--   Definitions and structural lemmas for Ncard Bi Union Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/NcardBiUnionLe.lean

import Definitions.hex_2d.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_Variation
import Definitions.hex_30.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsInSiegelSetBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain Matrix
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RegInt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.TruncKer GlobalTheory.Cusp
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace MainStatements.WeightKernel.Dec.DBase
end MainStatements.WeightKernel.Dec.DBase
namespace MainStatements.WeightKernel.Dec
open DBase
end MainStatements.WeightKernel.Dec


