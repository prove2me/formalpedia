-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.eq_zero_of_pairK_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:14.779581+00:00
-- url     : https://prove2.me/submissions/7c51f945-9e57-421d-882b-6e1780c32ae9

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Theorems.hex_17.hex_06.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_field_of_char
import Theorems.hex_2f.hex_8f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normal_of_char
import Theorems.hex_3b.hex_10.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cyclic_of_char
import Theorems.hex_d0.hex_67.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_eq_zero_iff
import Theorems.hex_5b.hex_ae.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_index_normGrp_cyclic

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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (χ : charGrp (GK p K)) (h : ∀ a, pairK p K a χ = 0) : χ = 0 := by
  obtain ⟨L, hKL, hL, hχ⟩ := exists_field_of_char hK χ
  have hN := normal_of_char χ hχ
  obtain ⟨g₀, hg⟩ := cyclic_of_char hL χ hχ
  have h1 : normGrp p K L = ⊤ := eq_top_iff.2 fun a _ => (pairK_eq_zero_iff hK hL hKL a χ hχ).1 (h a)
  have h2 := index_normGrp_cyclic hK hL hKL g₀ hg
  rw [h1, Subgroup.index_top] at h2
  have h3 : subG p K L = ⊤ := Subgroup.index_eq_one.1 h2.symm
  refine Subtype.ext (AddMonoidHom.ext fun g => ?_)
  exact (hχ (Additive.toMul g)).2 (h3 ▸ Subgroup.mem_top _)
end ReciprocityTheory.DiscreteGroups.LocalClassField
