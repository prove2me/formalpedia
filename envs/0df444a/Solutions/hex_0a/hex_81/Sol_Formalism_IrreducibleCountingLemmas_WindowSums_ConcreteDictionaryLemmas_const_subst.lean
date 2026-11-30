-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.const_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:35:32.539403+00:00
-- url     : https://prove2.me/submissions/72fdd755-801a-43a9-b9d2-05bf02b93285

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (h f : PowerSeries ℤ_[l]) (hh : constantCoeff h = 0) :
    constantCoeff (subst h f) = constantCoeff f := by
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh
  have h1 : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [h1]
  rw [subst_add hs, map_add]
  have h2 : constantCoeff (subst h (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hh _ (by simp)
  rw [h2, add_zero, subst_C]
  exact constantCoeff_C _
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
