-- Prove2me | Definitions.hex_1b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormNatCastCoprime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormNatCastCoprime
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:20:59.216174+00:00
-- url     : https://prove2.me/theorems/1b2e0680-ec1e-5eba-b24e-01858f0c34ae
-- title:
--   Norm Nat Cast Coprime
-- statement:
--   Definitions and structural lemmas for Norm Nat Cast Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormNatCastCoprime.lean

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetsPairing
noncomputable section
namespace GlobalTheory.UnitaryBases
section General
variable {E : Type} [Field E] [StarRing E] {N : ℕ}
variable [NumberField E]
end General
end GlobalTheory.UnitaryBases


