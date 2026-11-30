-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.mem_normGrp_iff_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:56:27.20747+00:00
-- url     : https://prove2.me/submissions/25cf65a8-57bc-4085-806a-27657ad9eb97

import Mathlib
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Theorems.hex_13.hex_db.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_kToLayer_val
import Theorems.hex_87.hex_44.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layer_val_mem
import Theorems.hex_3a.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_layer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
theorem _root_.solution (h : K ≤ L) [(subG p K L).Normal] [Fintype (GalLK p K L)] (a : Kˣ) :
    a ∈ normGrp p K L ↔ ∃ y : (layer p K L).V, ∑ g, (layer p K L).rho g y = kToLayer p K L (Additive.ofMul a) := by
  rw [mem_normGrp_iff]
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨toLayer p ⟨y, hy⟩, Subtype.ext ?_⟩
    rw [← normHom_layer h, kToLayer_val]
    exact e
  · rintro ⟨y, hy⟩
    refine ⟨y.1, layer_val_mem h y, ?_⟩
    rw [normHom_layer h, hy, kToLayer_val]
end ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
