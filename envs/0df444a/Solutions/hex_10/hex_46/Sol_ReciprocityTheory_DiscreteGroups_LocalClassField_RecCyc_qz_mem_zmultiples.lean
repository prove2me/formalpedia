-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.qz_mem_zmultiples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:43:38.78516+00:00
-- url     : https://prove2.me/submissions/726b0263-7697-4e70-8cee-08fa00ab207b

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA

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
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
theorem _root_.solution {n : ℕ} (hn : 0 < n) (x : QZ) (hx : n • x = 0) :
    x ∈ AddSubgroup.zmultiples (QuotientAddGroup.mk ((1 : ℚ) / n) : QZ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : (QuotientAddGroup.mk (n • q) : QZ) = 0 := hx
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h1
  have hk' : (k : ℚ) = n • q := hk
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
  show (QuotientAddGroup.mk (k • ((1 : ℚ) / n)) : QZ) = _
  congr 1
  rw [zsmul_eq_mul, hk', nsmul_eq_mul]
  field_simp
end ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
