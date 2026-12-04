-- Prove2me | Definitions.hex_1e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairingStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:02.230569+00:00
-- url     : https://prove2.me/theorems/1e5be0f0-0bf5-5aa5-b9a8-12143229b993
-- title:
--   Bessel Norm Sq Eq Const Mul Arch Pairing Statement
-- statement:
--   Definitions and structural lemmas for Bessel Norm Sq Eq Const Mul Arch Pairing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselNormSqEqConstMulArchPairingStatement.lean

import Mathlib
import Definitions.hex_d8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairing
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


