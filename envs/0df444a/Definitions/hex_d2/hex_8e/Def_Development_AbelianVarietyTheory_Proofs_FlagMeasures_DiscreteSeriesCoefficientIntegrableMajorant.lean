-- Prove2me | Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientIntegrableMajorant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientIntegrableMajorant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:59.517149+00:00
-- url     : https://prove2.me/theorems/d28e1571-e775-5e41-b6d4-2c0e8c8f9ac8
-- title:
--   Discrete Series Coefficient Integrable Majorant
-- statement:
--   Definitions and structural lemmas for Discrete Series Coefficient Integrable Majorant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesCoefficientIntegrableMajorant.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
namespace GlobalTheory.Dec.PhMajProof
end GlobalTheory.Dec.PhMajProof


