-- Prove2me | Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:25:24.71555+00:00
-- url     : https://prove2.me/theorems/ae98a8c8-4fb9-40fd-91b1-a0d78692b26a
-- title:
--   One Le GN
-- statement:
--   Definitions and structural lemmas for One Le GN, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants
def sg (k r i : ℕ) : ℕ := if i < r ∨ r + k < i then 2 * r + k - i else i
section frob
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup
end frob
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA


