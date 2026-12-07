-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.kToLayer_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:02.080426+00:00
-- url     : https://prove2.me/submissions/f96b6e56-4ba2-411b-83d2-b82a26819d1a

import Mathlib
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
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
theorem solution [(subG p K L).Normal] (a : Additive Kˣ) : (kToLayer p K L a).1 = ofK p K a := by 
  rfl
