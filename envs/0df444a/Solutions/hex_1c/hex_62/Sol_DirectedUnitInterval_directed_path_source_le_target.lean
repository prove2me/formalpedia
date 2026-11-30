-- Prove2me | solution 1 for DirectedUnitInterval.directed_path_source_le_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:19:28.468177+00:00
-- url     : https://prove2.me/submissions/f5c85547-3cb1-4571-9832-4b058c727ba5

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Theorems.hex_2d.hex_e4.Thm_monotone_path_source_le_target


set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval
namespace DirectedUnitInterval
theorem _root_.solution {t₀ t₁ : I} {γ : Path t₀ t₁} (γ_dipath : IsDipath γ) : t₀ ≤ t₁ :=
  monotone_path_source_le_target γ_dipath
end DirectedUnitInterval
