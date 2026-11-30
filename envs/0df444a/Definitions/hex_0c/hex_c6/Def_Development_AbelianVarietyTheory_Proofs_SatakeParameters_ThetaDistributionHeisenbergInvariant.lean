-- Prove2me | Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:21.146923+00:00
-- url     : https://prove2.me/theorems/0cc6117a-d872-42f2-8c93-049e065710c8
-- title:
--   Theta Distribution Heisenberg Invariant
-- statement:
--   Definitions and structural lemmas for Theta Distribution Heisenberg Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionHeisenbergInvariant.lean

import Mathlib
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_f4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNilpotentOfTracePow
import Definitions.hex_45.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.UnipNormalTrace
open Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
end GlobalTheory.UnipNormalTrace


