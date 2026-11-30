-- Prove2me | solution 1 for ColomboGeneralK2.Odd.orderedChamber_isFundamentalDomain_of_ae_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:07.39614+00:00
-- url     : https://prove2.me/submissions/e26d1eda-d3c9-4f39-967f-22e344f14522

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Theorems.hex_f7.hex_c4.Thm_ColomboGeneralK2_Odd_measurableSet_orderedChamber
import Theorems.hex_f9.hex_e7.Thm_ColomboGeneralK2_Odd_exists_perm_smul_mem_orderedChamber
import Theorems.hex_23.hex_2b.Thm_ColomboGeneralK2_Odd_disjoint_smul_orderedChamber

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat}
    (hae : ∀ᵐ t : Fin m → Real ∂tupleVolume m, Function.Injective t) :
    IsFundamentalDomain (Equiv.Perm (Fin m)) (orderedChamber m)
      (tupleVolume m) := by
  refine IsFundamentalDomain.mk''
    (measurableSet_orderedChamber m).nullMeasurableSet ?_ ?_ ?_
  · filter_upwards [hae] with t ht
    exact exists_perm_smul_mem_orderedChamber t ht
  · intro σ hσ
    exact (disjoint_smul_orderedChamber σ hσ).aedisjoint
  · intro σ
    exact (tuplePerm_measurePreserving σ).quasiMeasurePreserving
end ColomboGeneralK2.Odd
