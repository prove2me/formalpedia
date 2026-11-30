-- Prove2me | Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSumStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:11:38.655187+00:00
-- url     : https://prove2.me/theorems/bb7c36e5-521c-599a-a4a0-a5b08295850b
-- title:
--   Bessel Function Locality Invariant Factor Finite Sum Statement
-- statement:
--   Definitions and structural lemmas for Bessel Function Locality Invariant Factor Finite Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselFunctionLocalityInvariantFactorFiniteSumStatement.lean

import Mathlib
import Definitions.hex_01.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSum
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


