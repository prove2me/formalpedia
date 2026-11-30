-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.relIndex_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:29.422616+00:00
-- url     : https://prove2.me/submissions/8975cdbe-bfc6-4ef9-b077-ab1dd267a648

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_19.hex_78.Thm_GlobalTheory_LatticePairSum_stdLat_eq_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (H : AddSubgroup (Fin r → K)) :
    H.relIndex (stdLat O K r).toAddSubgroup =
      (H.comap (incl O K r).toAddMonoidHom).index := by
  have h : (stdLat O K r).toAddSubgroup =
      (⊤ : AddSubgroup (Fin r → O)).map (incl O K r).toAddMonoidHom := by
    ext v
    rw [Submodule.mem_toAddSubgroup, stdLat_eq_range]
    simp
  rw [h, ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right]
end GlobalTheory.LatticePairSum
