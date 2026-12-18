-- Prove2me | solution 1 for GlobalTheory.DenSumPf.absK_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:39:25.36246+00:00
-- url     : https://prove2.me/submissions/9e4d78ab-d827-4fcb-9f8f-b44066727f62

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_63.hex_e3.Thm_GlobalTheory_DenSumPf_kap_le
import Theorems.hex_cb.hex_5d.Thm_Formalism_MainNotions_Lnk_card_Tau
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.SqTop
variable {D : D7}
namespace GlobalTheory.DenSumPf
theorem _root_.solution (large₂ : SizeData₂ D) (hR : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂) (i j : Fin D.R.m) (s : ℕ) :
    (Formalism.PairingDivisionLocalBalance.absK (kap D 1 i j s) : ℝ) ≤ D.R.f * (5 * large₂.sc.b) := by
  unfold Formalism.PairingDivisionLocalBalance.absK
  push_cast
  calc ∑ τ, (kap D 1 i j s τ : ℝ) ≤ ∑ _τ : D.what₂.Tau, 5 * large₂.sc.b :=
        Finset.sum_le_sum fun τ _ => kap_le large₂ hR i j s τ
    _ = D.R.f * (5 * large₂.sc.b) := by rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul]
end GlobalTheory.DenSumPf
