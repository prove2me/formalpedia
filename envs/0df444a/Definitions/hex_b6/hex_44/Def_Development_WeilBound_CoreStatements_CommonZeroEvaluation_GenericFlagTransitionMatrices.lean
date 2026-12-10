-- Prove2me | Definitions.hex_b6.hex_44.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenericFlagTransitionMatrices
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenericFlagTransitionMatrices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T09:00:41.011406+00:00
-- url     : https://prove2.me/theorems/b644bef9-2091-56be-8a2e-61013ef5ace4
-- title:
--   Generic Flag Transition Matrices
-- statement:
--   Definitions and structural lemmas for Generic Flag Transition Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenericFlagTransitionMatrices.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_73.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericLuDecompositionUnique
import Definitions.hex_1d.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuFactorsGenerateSameField
import Definitions.hex_1d.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoin
import Definitions.hex_b3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTriangularChange
import Definitions.hex_77.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsCompatibleLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
namespace ModelDimension
end ModelDimension


