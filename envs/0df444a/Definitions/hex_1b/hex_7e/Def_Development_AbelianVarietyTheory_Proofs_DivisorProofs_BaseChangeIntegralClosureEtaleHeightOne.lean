-- Prove2me | Definitions.hex_1b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIntegralClosureEtaleHeightOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIntegralClosureEtaleHeightOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:45:57.050667+00:00
-- url     : https://prove2.me/theorems/1b7e1051-e556-51b2-9bea-292cce8fd260
-- title:
--   Base Change Integral Closure Etale Height One
-- statement:
--   Definitions and structural lemmas for Base Change Integral Closure Etale Height One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIntegralClosureEtaleHeightOne.lean

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_7a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerBaseChangedReductionEqSpanXStatement
import Definitions.hex_b8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAtPrimeEtaleCompat
import Definitions.hex_c5.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalLocalRingEtaleBaseChange
import Definitions.hex_e9.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTorsorEtaleHeightOneAbhyankarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC


