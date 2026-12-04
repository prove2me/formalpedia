-- Prove2me | Definitions.hex_3b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralGLPullbackContinuousRingEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralGLPullbackContinuousRingEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:48:35.313631+00:00
-- url     : https://prove2.me/theorems/3b602909-7cf1-5922-b296-dcdc3c5d3095
-- title:
--   Integral GLPullback Continuous Ring Equiv
-- statement:
--   Definitions and structural lemmas for Integral GLPullback Continuous Ring Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralGLPullbackContinuousRingEquiv.lean

import Mathlib
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedNeBotOfFixedVector
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.IntegralPullback
open Filter Topology ValuativeRel
end GlobalTheory.IntegralPullback


