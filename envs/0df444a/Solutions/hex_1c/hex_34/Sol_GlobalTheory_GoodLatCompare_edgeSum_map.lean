-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.edgeSum_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:15:18.353165+00:00
-- url     : https://prove2.me/submissions/97a03169-fec6-4acf-a07b-6894a3a04745

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
variable {κ κ' : Type} [CommRing κ] [CommRing κ'] {r : ℕ}
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution (i : κ ≃+* κ') (g : GL (Fin r) κ) :
    edgeSum supEdge (Matrix.GeneralLinearGroup.map (i : κ →+* κ') g) = i (edgeSum supEdge g) := by
  unfold edgeSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · rw [map_zero]
end GlobalTheory.GoodLatCompare
