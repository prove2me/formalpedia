-- Prove2me | solution 1 for GlobalTheory.T.exists_parameter_function_of_fibreDeriv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:32:19.767796+00:00
-- url     : https://prove2.me/submissions/7737fb2c-1d36-4aee-b76a-e5930a345303

import Mathlib
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterFunctionOfFibreDerivZero
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterFunctionOfFibreDerivZeroStatement
import Theorems.hex_dc.hex_c0.Thm_GlobalTheory_AnPer_Charts_exists_cst_of_dw_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → ∀ (a : ∀ k, Hol (K.W k)), (∀ k k' (e : K.le 0 k' k), sh e (a k) = a k') → (∀ k i, dw i (a k) = 0) → ∃ p : Hol F.V, ∀ k, a k = K.cst k p := by
  first | exact @GlobalTheory.AnPer.Charts.exists_cst_of_dw_eq_zero | exact GlobalTheory.AnPer.Charts.exists_cst_of_dw_eq_zero | (intros; apply GlobalTheory.AnPer.Charts.exists_cst_of_dw_eq_zero <;> assumption)
end _root_.GlobalTheory.T
