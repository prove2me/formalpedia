-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.CharModel.isEtaAlg_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:32.605608+00:00
-- url     : https://prove2.me/submissions/97bd918f-2f6a-45e3-be47-f6fb637e37a1

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.CharModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr.CharModel
theorem _root_.solution {χ : HChar H.E} (h : IsEtaAlg H χ) (k : H.Eˣ) :
    ((χ.inf k : ℂˣ) : ℂ) * ∏ g : R.Psi, ((‖embPsi H g (k : H.E)‖ : ℝ) : ℂ) =
      (∏ g : R.Psi, embPsi H g (k : H.E)) * ∏ φ : H.E →+* ℂ, ((‖φ (k : H.E)‖ : ℝ) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) := by
  obtain ⟨η, hη, -, ν, hν, rfl⟩ := h
  rw [HChar.inf_mul, Units.val_mul, hη.inf k, hν.2.2 k, mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun g _ => ?_
  have h0 : ((‖embPsi H g (k : H.E)‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 ((map_ne_zero _).2 k.ne_zero)
  rw [zpow_one, div_mul_cancel₀ _ h0]
end GlobalTheory.Mem.Chr.CharModel
