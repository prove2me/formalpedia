-- Prove2me | Definitions.hex_a8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundSmoothDecayingCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundSmoothDecayingCoefficients
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:02:05.100162+00:00
-- url     : https://prove2.me/theorems/a840e677-971b-58e0-ac6d-11bcf1b126f2
-- title:
--   Word Bound Smooth Decaying Coefficients
-- statement:
--   Definitions and structural lemmas for Word Bound Smooth Decaying Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordBoundSmoothDecayingCoefficients.lean

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_fc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundCompactSupportCoefficientsStatement
import Definitions.hex_14.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_VecOpApplyCutFEq
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedDerivBddOfEventuallyConst
import Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOfIsPolyDeg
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
end GlobalTheory.HatNF


