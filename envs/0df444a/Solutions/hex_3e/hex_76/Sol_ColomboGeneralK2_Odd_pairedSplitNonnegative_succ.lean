-- Prove2me | solution 1 for ColomboGeneralK2.Odd.pairedSplitNonnegative_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:14.900823+00:00
-- url     : https://prove2.me/submissions/1ae283fd-7f20-4221-bbc6-cd4cd0b54f94

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_cc.hex_bc.Thm_ColomboGeneralK2_Odd_splitDet_volterra_succ
import Theorems.hex_6d.hex_7d.Thm_ColomboGeneralK2_Odd_volterraIntegrand_nonnegative_of_paired
import Theorems.hex_f7.hex_c4.Thm_ColomboGeneralK2_Odd_measurableSet_orderedChamber


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m p : Nat}
    {x : Fin (2 * m) → Real} :
    PairedSplitNonnegative p x → PairedSplitNonnegative (p + 1) x := by
  intro hSplit s u hs hu hsu
  rw [splitDet_volterra_succ]
  apply mul_nonneg (pow_nonneg (by positivity) _)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem
    ((measurableSet_orderedChamber m).prod (measurableSet_orderedChamber m))] with z hz
  exact volterraIntegrand_nonnegative_of_paired hSplit hs hu hsu hz.1 hz.2
end ColomboGeneralK2.Odd
