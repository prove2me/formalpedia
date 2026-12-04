-- Prove2me | Definitions.hex_11.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRadialPartPolyDiffOperatorClosed
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRadialPartPolyDiffOperatorClosed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:40.614029+00:00
-- url     : https://prove2.me/theorems/1186b01d-90d2-554b-9c2a-1825ed577d0f
-- title:
--   Is Radial Part Poly Diff Operator Closed
-- statement:
--   Definitions and structural lemmas for Is Radial Part Poly Diff Operator Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsRadialPartPolyDiffOperatorClosed.lean

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyOpExistsComposition
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end
end GlobalTheory.HatNF


