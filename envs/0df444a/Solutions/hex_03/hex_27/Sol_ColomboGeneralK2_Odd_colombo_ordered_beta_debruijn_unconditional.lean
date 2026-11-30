-- Prove2me | solution 1 for ColomboGeneralK2.Odd.colombo_ordered_beta_debruijn_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:04.120609+00:00
-- url     : https://prove2.me/submissions/9b3201e7-6397-4c03-a118-afa229d38041

import Definitions.hex_5d.hex_89.Def_ColomboGeneralK2_OddBetaIntegral
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
import Theorems.hex_68.hex_af.Thm_ColomboGeneralK2_Odd_colombo_ordered_beta_debruijn
import Theorems.hex_e8.hex_8a.Thm_ColomboGeneralK2_Odd_betaColumns_pairIntegrable


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    groupingSign m * recursivePf m (powerDifference x (2 * r + 1)) =
      betaConstant r ^ m *
        ∫ t in orderedChamber m,
          (groupedSplitMatrix r x t).det ∂tupleVolume m := by
  exact colombo_ordered_beta_debruijn r x (betaColumns_pairIntegrable r x)
end ColomboGeneralK2.Odd
