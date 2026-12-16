-- Prove2me | Definitions.hex_43.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_TheoremKOfMod
-- name    : Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_TheoremKOfMod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:22:08.547479+00:00
-- url     : https://prove2.me/theorems/43d6d919-f67e-5d01-9758-25ab5538c342
-- title:
--   Theorem KOf Mod
-- statement:
--   Definitions and structural lemmas for Theorem KOf Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/FiniteClosure/TheoremKOfMod.lean

import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Definitions.hex_90.hex_90.Def_Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
import Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
import Definitions.hex_06.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunTop
import Definitions.hex_29.hex_84.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ModSt2
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Definitions.hex_b2.hex_71.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_PublishedTheoremStatements_SiegelSetUnitaryHolds
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.ThKR
open PositivityTheory.Sph GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end PositivityTheory.ThKR


