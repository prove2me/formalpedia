-- Prove2me | solution 3 for GroundTheory.LocalField.quotientRangeNormUnitsEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:44:04.915706+00:00
-- url     : https://prove2.me/submissions/ecd1b4a4-38d5-4bc7-8946-c00063076d3c

import Mathlib
import Definitions.hex_88.hex_9a.Def_GroundTheory_LocalFields_UnramifiedDefs
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_03.hex_c1.Def_GroundTheory_LocalFields_FilteredSurj
import Definitions.hex_f9.hex_05.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndex
import Definitions.hex_4a.hex_38.Def_GroundTheory_LocalFields_UnramifiedNormSurj
import Theorems.hex_a5.hex_f4.Thm_GroundTheory_Global_div_mem_unitFiltration_iff
import Theorems.hex_91.hex_4f.Thm_GroundTheory_Global_filtrationComplete_unitFiltration
import Theorems.hex_37.hex_58.Thm_GroundTheory_Global_filtrationSeparated_unitFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Filter Polynomial
open GroundTheory.Global (filtrationComplete_unitFiltration filtrationSeparated_unitFiltration
  div_mem_unitFiltration_iff)
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsUnramified K L]
theorem solution (x : Kˣ) :
    quotientRangeNormUnitsEquiv K L (QuotientGroup.mk x) = ordModFinrank K L x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold quotientRangeNormUnitsEquiv; try unfold QuotientGroup.mk; try unfold ordModFinrank; first | rfl | ring | abel | norm_num | simp_all | grind)
