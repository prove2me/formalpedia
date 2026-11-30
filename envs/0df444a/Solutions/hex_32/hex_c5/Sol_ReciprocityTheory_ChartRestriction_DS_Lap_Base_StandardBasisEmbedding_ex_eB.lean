-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.ex_eB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:33:07.269219+00:00
-- url     : https://prove2.me/submissions/2d324fdb-2305-446a-aa6d-8adf592ccc95

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}
private theorem eB_val_eq_add (q : Fin k) : (eB k r q).val = r + q.val := rfl
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
theorem _root_.solution {i : Fin (2 * r + k + 1)} (hi : bl k r i) : ∃ q, i = eB k r q := by
  have hi' : r ≤ i.val ∧ i.val < r + k := hi
  refine ⟨⟨i.val - r, by omega⟩, Fin.ext ?_⟩
  rw [eB_val_eq_add]
  show i.val = r + (i.val - r)
  omega
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
