-- Prove2me | Definitions.hex_90.hex_90.Def_Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:46:21.929056+00:00
-- url     : https://prove2.me/theorems/90904ff2-12e8-51d6-af29-d74d8d1159f5
-- title:
--   Theorem KSph Of
-- statement:
--   Definitions and structural lemmas for Theorem KSph Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/TheoremKSphOf.lean

import Definitions.hex_3c.hex_93.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_CloseSph
import Definitions.hex_23.hex_aa.Def_Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_RamifiedMultiplicityOne
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_29.hex_7d.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FinInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Sph
open PositivityTheory.ThKR GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end PositivityTheory.Sph


