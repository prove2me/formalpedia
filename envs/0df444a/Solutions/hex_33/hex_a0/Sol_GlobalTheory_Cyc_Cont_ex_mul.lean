-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.ex_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:49:55.490678+00:00
-- url     : https://prove2.me/submissions/39caf81c-e0bc-49f9-9712-501e3a443f47

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_68.hex_77.Thm_GlobalTheory_Cyc_Cont_Bd_mul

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
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution {r : ℝ} (hr : 0 < r) {a b : K⟦X⟧} (ha : ∃ c, Bd r c a) (hb : ∃ c, Bd r c b) :
    ∃ c, Bd r c (a * b) := by
  obtain ⟨c, ha⟩ := ha
  obtain ⟨c', hb⟩ := hb
  exact ⟨_, ha.mul hr hb⟩
end GlobalTheory.Cyc.Cont
