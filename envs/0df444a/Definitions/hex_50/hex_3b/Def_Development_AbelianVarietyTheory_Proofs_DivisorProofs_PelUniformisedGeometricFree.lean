-- Prove2me | Definitions.hex_50.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelUniformisedGeometricFree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelUniformisedGeometricFree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:24:06.906291+00:00
-- url     : https://prove2.me/theorems/503bac91-ecb6-5829-98fa-b428be678233
-- title:
--   Pel Uniformised Geometric Free
-- statement:
--   Definitions and structural lemmas for Pel Uniformised Geometric Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelUniformisedGeometricFree.lean

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace GlobalTheory.OrbDesc
variable {H : Type} [Group H]
end GlobalTheory.OrbDesc


