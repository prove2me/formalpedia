-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.whit_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:21.851307+00:00
-- url     : https://prove2.me/submissions/0a85d532-a065-45d5-a73e-ca14b5e68f93

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_a0.hex_91.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_colT_supp
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_80.hex_72.Thm_GlobalTheory_CuspGeneric_whit_succ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}
namespace PositivityTheory.AdelicQuotientData.primeSetTwoBounds
theorem _root_.solution {C : Set (Fin k → Ad E)} (m : ℕ) :
    ∀ f : GA E k → ℂ, (∀ g, lastRow g ∉ C → f g = 0) → ∀ g, lastRow g ∉ C → whit ψ m f g = 0 := by
  induction m with
  | zero => intro f hf; exact hf
  | succ m ih => intro f hf; rw [whit_succ]; exact ih _ (colT_supp hf (m + 1))
end PositivityTheory.AdelicQuotientData.primeSetTwoBounds
