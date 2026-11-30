-- Prove2me | Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayInputsOfDecAll
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayInputsOfDecAll
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:34.523972+00:00
-- url     : https://prove2.me/theorems/b5d3a5ee-2c2c-440d-9035-f9b222c86854
-- title:
--   Decay Inputs Of Dec All
-- statement:
--   Definitions and structural lemmas for Decay Inputs Of Dec All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DecayInputsOfDecAll.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_1f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecSmoothAtGapOfDecSmooth
import Definitions.hex_59.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DFactsHolds
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DecTransport
open Matrix Finset
open scoped InnerProductSpace
open Formalism.QuantumDeterminants (UH Hpk IsHCParam GapAtLeast)
open Formalism.FourierDecayAlt.B (gN)
open GlobalTheory.Count (dOp rkR)
open GlobalTheory.IndefiniteRowSideFullHecke.SideNormalisedGap (Mat decExp dimV DecGap DecKFin DecSmooth)
end GlobalTheory.DecTransport


