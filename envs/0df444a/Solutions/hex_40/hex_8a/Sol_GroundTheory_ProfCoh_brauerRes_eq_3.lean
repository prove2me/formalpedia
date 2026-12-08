-- Prove2me | solution 3 for GroundTheory.ProfCoh.brauerRes_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:26:49.91089+00:00
-- url     : https://prove2.me/submissions/a482d988-2fc4-4fef-88e1-b12ef6b5c687

import Mathlib
import Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
import Definitions.hex_1c.hex_52.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F' Ω] [Algebra F Ω]
  [IsScalarTower F F' Ω]
variable [IsGalois F Ω] [IsGalois F' Ω]
theorem solution : brauerRes F F' Ω = cohomologyMapAlong (AlgEquiv.restrictScalarsHom F)
    (continuous_restrictScalarsHom_of_tower F F' Ω) (galUnitsResScalars F F' Ω) 2 := by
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
  | (try unfold brauerRes; try unfold cohomologyMapAlong; try unfold AlgEquiv.restrictScalarsHom; first | rfl | ring | abel | norm_num | simp_all | grind)
