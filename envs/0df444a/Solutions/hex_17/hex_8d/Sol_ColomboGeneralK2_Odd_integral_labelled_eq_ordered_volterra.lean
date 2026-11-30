-- Prove2me | solution 1 for ColomboGeneralK2.Odd.integral_labelled_eq_ordered_volterra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:02.325324+00:00
-- url     : https://prove2.me/submissions/2bee76a3-d836-48a4-94d7-2b94dfa4ae72

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_9a.hex_52.Thm_ColomboGeneralK2_Odd_pairedOrderedChamber_isFundamentalDomain
import Theorems.hex_e6.hex_81.Thm_ColomboGeneralK2_Odd_sum_pairPerm_labelledVolterraDet
import Theorems.hex_ff.hex_26.Thm_ColomboGeneralK2_Odd_labelledVolterraDet_prod_integrable

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    (∫ z : (Fin m → Real) × (Fin m → Real),
        labelledVolterraDet q x s u z.1 z.2
        ∂((tupleVolume m).prod (tupleVolume m))) =
      ∫ z in orderedChamber m ×ˢ orderedChamber m,
        volterraIntegrand q x s u z
        ∂((tupleVolume m).prod (tupleVolume m)) := by
  let F : (Fin m → Real) × (Fin m → Real) → Real :=
    fun z ↦ labelledVolterraDet q x s u z.1 z.2
  have hF : Integrable F ((tupleVolume m).prod (tupleVolume m)) :=
    labelledVolterraDet_prod_integrable q x s u
  calc
    (∫ z : (Fin m → Real) × (Fin m → Real),
        labelledVolterraDet q x s u z.1 z.2
        ∂((tupleVolume m).prod (tupleVolume m))) =
        ∑' g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
          ∫ z in orderedChamber m ×ˢ orderedChamber m,
            F (g • z) ∂((tupleVolume m).prod (tupleVolume m)) :=
      (pairedOrderedChamber_isFundamentalDomain m).integral_eq_tsum'' F hF
    _ = ∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
          ∫ z in orderedChamber m ×ˢ orderedChamber m,
            F (g • z) ∂((tupleVolume m).prod (tupleVolume m)) := by
      rw [tsum_fintype]
    _ = ∫ z in orderedChamber m ×ˢ orderedChamber m,
          ∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), F (g • z)
          ∂((tupleVolume m).prod (tupleVolume m)) := by
      symm
      rw [integral_finsetSum Finset.univ]
      intro g hg
      exact ((pairTuplePerm_measurePreserving g).integrable_comp_of_integrable hF).integrableOn
    _ = ∫ z in orderedChamber m ×ˢ orderedChamber m,
        volterraIntegrand q x s u z
        ∂((tupleVolume m).prod (tupleVolume m)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact sum_pairPerm_labelledVolterraDet q x s u z.1 z.2
end ColomboGeneralK2.Odd
