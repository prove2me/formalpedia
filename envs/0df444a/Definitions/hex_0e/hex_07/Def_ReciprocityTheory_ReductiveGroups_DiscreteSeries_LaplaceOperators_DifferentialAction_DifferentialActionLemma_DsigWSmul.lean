-- Prove2me | Definitions.hex_0e.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_DifferentialAction_DifferentialActionLemma_DsigWSmul
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_DifferentialAction_DifferentialActionLemma_DsigWSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:31:34.588917+00:00
-- url     : https://prove2.me/theorems/0e07918d-3102-54c1-a8ab-1f8d7ee4d44e
-- title:
--   Dsig WSmul
-- statement:
--   Definitions and structural lemmas for Dsig WSmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/DifferentialAction/DifferentialActionLemma/DsigWSmul.lean

import Mathlib
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
end ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW


