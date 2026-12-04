-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.bd_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:09:26.041171+00:00
-- url     : https://prove2.me/submissions/7d24e855-3bf2-4424-9ddb-85a04668411c

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution {r : ℝ} {a : K⟦X⟧}
    (h : Filter.Tendsto (fun k : ℕ => ‖coeff k a‖ * r ^ k) Filter.atTop (nhds 0)) : ∃ c, Bd r c a := by
  obtain ⟨c, hc⟩ := h.bddAbove_range
  exact ⟨c, fun k => hc ⟨k, rfl⟩⟩
end GlobalTheory.Cyc.Cont
