-- Prove2me | solution 1 for DirectedMap.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:15:07.111181+00:00
-- url     : https://prove2.me/submissions/9e319d66-7278-4ba4-868f-50b032536773

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.coe_coe

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
namespace DirectedMap
theorem _root_.solution {f g : D(α, β)} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
end DirectedMap
