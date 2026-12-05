-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairBr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:54:01.282585+00:00
-- url     : https://prove2.me/submissions/1c66383e-a6d5-4b74-ae5f-4a00b26b7278

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_53.hex_4e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_add_left
import Theorems.hex_0d.hex_6d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique
import Theorems.hex_a9.hex_b2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isPairClass_pairBr
import Theorems.hex_20.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsInv_unique
import Theorems.hex_49.hex_00.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbarT_rho_ofK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (a b : Kˣ) (χ : charGrp (GK p K)) :
    pairBr p K (a * b) χ = pairBr p K a χ + pairBr p K b χ := by
  refine IsPairClass.unique (isPairClass_pairBr (a * b) χ) ?_
  rw [ofMul_mul, map_add]
  exact (isPairClass_pairBr a χ).add_left (fun g => kbarT_rho_ofK g _) (isPairClass_pairBr b χ)
end ReciprocityTheory.DiscreteGroups.LocalClassField
