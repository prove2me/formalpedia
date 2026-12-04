-- Prove2me | Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOfIsPolyDeg
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOfIsPolyDeg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:21.553628+00:00
-- url     : https://prove2.me/theorems/d130475a-1890-53e8-9a95-01104c257258
-- title:
--   Continuous Of Is Poly Deg
-- statement:
--   Definitions and structural lemmas for Continuous Of Is Poly Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousOfIsPolyDeg.lean

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF Filter Topology
namespace GlobalTheory.HatNF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.HatNF


