-- Prove2me | Definitions.hex_6c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFiniteAdelesAwayPBoundedDenominators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFiniteAdelesAwayPBoundedDenominators
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T02:55:08.828735+00:00
-- url     : https://prove2.me/theorems/6ce39b76-34da-5e69-a115-529a6bf9c52c
-- title:
--   Compact Finite Adeles Away PBounded Denominators
-- statement:
--   Definitions and structural lemmas for Compact Finite Adeles Away PBounded Denominators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactFiniteAdelesAwayPBoundedDenominators.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_84.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrderPullbackAlongHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.DenAwayCpt
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GlobalTheory.DenAway
end GlobalTheory.DenAwayCpt


