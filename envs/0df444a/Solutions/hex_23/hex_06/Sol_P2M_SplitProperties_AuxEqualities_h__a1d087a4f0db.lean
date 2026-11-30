-- Prove2me | solution 1 for P2M_SplitProperties_AuxEqualities_h__a1d087a4f0db
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:27:12.790036+00:00
-- url     : https://prove2.me/submissions/e71c22f4-cff9-409c-aadb-b246ad360127

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_3f.hex_30.Thm_P2M_SplitProperties_AuxEqualities_h__d99e40a37761
import Theorems.hex_26.hex_a1.Thm_P2M_SplitProperties_AuxEqualities_h__748c6d683cb0

set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
variable {x₂ : X}
open SplitProperties.AuxEqualities
namespace SplitProperties.AuxEqualities
theorem _root_.solution (n : ℕ) : (↑n + 1 + 1 : ℝ) / (↑n + ↑n + 1 + 1 + 1 + 1) = 2⁻¹ := by
  rw [h₅ n]
  rw [mul_comm]
  rw [div_mul_eq_div_div]
  rw [div_self (h₃ n)]
  exact one_div _
end SplitProperties.AuxEqualities
