-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.kronecker_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:48.313354+00:00
-- url     : https://prove2.me/submissions/f81b66a5-ea4a-44f3-be9d-6b3fff9dda1c

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_9c.hex_07.Thm_GroundTheory_Global_Quadratic_heckeChar_ne_one
import Theorems.hex_e6.hex_2a.Thm_GroundTheory_Global_Quadratic_heckeCharacter_kronecker
import Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution : kronecker K ≠ 1 := by
  intro h
  apply heckeChar_ne_one K
  rw [← heckeCharacter_kronecker K, h]
  ext x
  rw [DirichletHecke.coe_heckeCharacter_apply]
  refine (MulChar.one_apply ((Units.isUnit _).map _)).trans ?_
  rfl
end GroundTheory.Global.Quadratic
