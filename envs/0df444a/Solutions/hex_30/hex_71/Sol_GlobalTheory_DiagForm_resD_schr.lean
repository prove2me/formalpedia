-- Prove2me | solution 1 for GlobalTheory.DiagForm.resD_schr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:13.824047+00:00
-- url     : https://prove2.me/submissions/bac7401f-19a4-447a-8e40-ac20f1ee4362

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Theorems.hex_98.hex_9d.Thm_GlobalTheory_DiagForm_dot_anti
import Theorems.hex_49.hex_a1.Thm_GlobalTheory_DiagForm_glue_add_shiftOf
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (x y : κ → AF F) (φ : (κ ⊕ κ → AF F) → ℂ) :
    resD F κ (schr ψ (Sum.elim x x, Sum.elim y (-y)) φ) = fun p => resD F κ φ (p + shiftOf x) := by
  funext p
  show ψ (Sum.elim (glue p) (glue p) ⬝ᵥ Sum.elim y (-y) + ⅟(2 : AF F) * (Sum.elim x x ⬝ᵥ Sum.elim y (-y))) *
      φ (Sum.elim (glue p) (glue p) + Sum.elim x x) = φ (Sum.elim (glue (p + shiftOf x)) (glue (p + shiftOf x)))
  rw [dot_anti, dot_anti, mul_zero, add_zero, AddChar.map_zero_eq_one, one_mul, glue_add_shiftOf]
  congr 1
  funext i
  cases i <;> rfl
end GlobalTheory.DiagForm
