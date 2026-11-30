-- Prove2me | Definitions.hex_6d.hex_07.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LocalToAdelic
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LocalToAdelic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:24.073312+00:00
-- url     : https://prove2.me/theorems/6d071356-7daf-500f-9a68-cde5e468112c
-- title:
--   Local To Adelic
-- statement:
--   Definitions and structural lemmas for Local To Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/LocalToAdelic.lean

import Definitions.hex_5b.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Assembly
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Definitions.hex_b4.hex_39.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CptLact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
open IsDedekindDomain
open scoped TensorProduct
end PositivityTheory.EqVol


