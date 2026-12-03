-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_vK_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:54:09.372096+00:00
-- url     : https://prove2.me/submissions/5a452ada-d0e4-4780-9066-85a5e1fb9132

import Theorems.hex_db.hex_4d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_surjective
import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem solution (hK : FiniteDimensional ℚ_[p] K) : ∃ π : Kˣ, vK p K π = 1 := by
  exact vK_surjective p K hK 1
