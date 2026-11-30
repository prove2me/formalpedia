-- Prove2me | Definitions.hex_b0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDet
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:12:36.32675+00:00
-- url     : https://prove2.me/theorems/b0d0b4b5-5848-4b60-b092-f216fa488a0c
-- title:
--   Om Quotient Twist Det
-- statement:
--   Definitions and structural lemmas for Om Quotient Twist Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTwistDet.lean

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
namespace GlobalTheory.OmTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.OmTwist


