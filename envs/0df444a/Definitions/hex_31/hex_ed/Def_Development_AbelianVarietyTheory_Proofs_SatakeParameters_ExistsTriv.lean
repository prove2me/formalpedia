-- Prove2me | Definitions.hex_31.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTriv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTriv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:08:37.509674+00:00
-- url     : https://prove2.me/theorems/31ed13a5-e26e-5788-9a1c-925dc43aca2a
-- title:
--   Exists Triv
-- statement:
--   Definitions and structural lemmas for Exists Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTriv.lean

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open scoped Matrix
namespace GlobalTheory.RepEqAt
section General
open Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
end General
end GlobalTheory.RepEqAt


