-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.classNumber_mul_regulator_eq_of_discr_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:55.378164+00:00
-- url     : https://prove2.me/submissions/26285cb8-4f52-4de6-8b46-7ef6199ffc56

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_c0.hex_93.Thm_GroundTheory_Global_Quadratic_LFunction_kronecker_one
import Theorems.hex_15.hex_cb.Thm_GroundTheory_Global_Quadratic_places_of_discr_pos
import Theorems.hex_6a.hex_1f.Thm_GroundTheory_Global_Quadratic_torsionOrder_eq_two_of_nrRealPlaces_pos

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
theorem _root_.solution (hd : 0 < discr K) :
    ((classNumber K * regulator K : ℝ) : ℂ) = Real.sqrt (discr K : ℝ) *
      DirichletCharacter.LFunction (kronecker K) 1 / 2 := by
  obtain ⟨h1, h2⟩ := places_of_discr_pos K hd
  have hw : torsionOrder K = 2 := torsionOrder_eq_two_of_nrRealPlaces_pos (by omega)
  have hd' : (0 : ℝ) < discr K := Int.cast_pos.2 hd
  rw [LFunction_kronecker_one, dedekindZeta_residue_def, h1, h2, hw, abs_of_pos hd']
  have hd0 : ((Real.sqrt (discr K : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd').ne'
  push_cast
  field_simp
end GroundTheory.Global.Quadratic
