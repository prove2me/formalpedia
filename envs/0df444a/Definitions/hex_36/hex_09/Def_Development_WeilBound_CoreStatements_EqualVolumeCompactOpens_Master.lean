-- Prove2me | Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:45:41.892195+00:00
-- url     : https://prove2.me/theorems/3609ba70-fb46-5ad0-a536-3b4dc6451541
-- title:
--   Master
-- statement:
--   Definitions and structural lemmas for Master, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]
end PositivityTheory.EqVol


