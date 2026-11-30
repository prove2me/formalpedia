-- Prove2me | Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:14:11.143463+00:00
-- url     : https://prove2.me/theorems/a47ed888-058b-44b7-ab7d-904bf2dd6516
-- title:
--   NChart
-- statement:
--   Definitions and structural lemmas for NChart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NChart.lean

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants
open scoped Matrix.Norms.Operator
def levB (k r : ℕ) (a : Fin (2 * r + k + 1)) : ℕ :=
  if a.val < r then a.val else if a.val ≤ r + k then r else a.val - k
def flipB (k r : ℕ) (a : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) :=
  if a.val < r ∨ r + k < a.val then ⟨2 * r + k - a.val, by omega⟩ else a
def sgnB (k r : ℕ) (a : Fin (2 * r + k + 1)) : ℂ := if a.val = r + k then -1 else 1
variable {k r : ℕ}
end ReciprocityTheory.ChartRestriction.DS.Lap.Base


