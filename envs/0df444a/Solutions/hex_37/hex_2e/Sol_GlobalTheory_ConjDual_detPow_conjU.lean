-- Prove2me | solution 1 for GlobalTheory.ConjDual.detPow_conjU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:10:40.771959+00:00
-- url     : https://prove2.me/submissions/2eaca614-fe85-468b-ac40-9601256742ef

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_dc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoUnitaryIrrepConjDual
import Theorems.hex_e9.hex_1b.Thm_GlobalTheory_OneFunctional_Contracts_congr
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_OneFunctional_conjU_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OneFunctional.conjU_coe



set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching Formalism.GradedWeylDivisibility Formalism.REAL
open scoped TensorProduct DirectSum Matrix
open GlobalTheory GlobalTheory.ConjDual
namespace GlobalTheory.ConjDual
theorem _root_.solution (n : ℕ) (g : U n) (c : ℤ) :
    detPow ℂ n (unitaryIncl n (conjU n g)) c = detPow ℂ n (unitaryIncl n g⁻¹) c := by
  unfold detPow
  congr 2
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply, unitaryIncl_coe,
    unitaryIncl_coe, conjU_coe, Matrix.det_transpose]
  rfl
end GlobalTheory.ConjDual
