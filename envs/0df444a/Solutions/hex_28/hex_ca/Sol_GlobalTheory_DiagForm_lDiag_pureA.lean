-- Prove2me | solution 1 for GlobalTheory.DiagForm.lDiag_pureA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:52:40.507685+00:00
-- url     : https://prove2.me/submissions/e3f1af07-cf71-4711-be18-c1c595556469

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Theorems.hex_c8.hex_ae.Thm_GlobalTheory_DiagForm_Lext_apply
import Theorems.hex_01.hex_6a.Thm_GlobalTheory_DiagForm_resD_pureA
import Theorems.hex_39.hex_b5.Thm_GlobalTheory_DiagForm_integrable_resD_pureA
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.DiagForm
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
attribute [local instance] GlobalTheory.DiagForm.measAf
attribute [local instance] GlobalTheory.DiagForm.borelAf
namespace GlobalTheory.DiagForm
theorem _root_.solution (f : SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ)
    {g : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F)) :
    lDiag F κ (pureA F f g) = (∫ v : Vf F κ, g (Sum.elim v v) ∂Measure.addHaar) *
      SchwartzMap.integralCLM ℂ (volume : Measure (Vi F κ)) (compD F κ f) := by
  rw [lDiag, LinearMap.comp_apply, Lext_apply _ (integrable_resD_pureA f hg),
    SchwartzMap.integralCLM_apply]
  have e : resD F κ (pureA F f g) = fun p => compD F κ f p.1 * g (Sum.elim p.2 p.2) :=
    funext (resD_pureA f g)
  rw [e, mu]
  exact (integral_prod_mul (fun u => compD F κ f u) (fun v : Vf F κ => g (Sum.elim v v))).trans (mul_comm _ _)
end GlobalTheory.DiagForm
