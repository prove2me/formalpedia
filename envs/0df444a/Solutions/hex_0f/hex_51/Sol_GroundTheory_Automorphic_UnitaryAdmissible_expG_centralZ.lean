-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.expG_centralZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:03:40.732041+00:00
-- url     : https://prove2.me/submissions/45a7d7d9-d3a7-47da-8ffb-116ee8a732db

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_cf.hex_d0.Thm_GroundTheory_Automorphic_UnitaryAdmissible_coe_zInf
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (t : ℝ) :
    (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie (centralZ K n)) =
      zInf K n ⟨Real.exp t, Real.exp_pos t⟩ := by
  apply Subtype.ext
  apply Units.ext
  rw [IsExpLieAlgebra.coe_expG, coe_zInf]
  change NormedSpace.exp (t • algebraMap ℝ (ArchMatrix K n) (centralExp K n)) = _
  rw [Algebra.smul_def, ← map_mul, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
  congr 1
  show Real.exp (t * centralExp K n) = Real.exp t ^ centralExp K n
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
end GroundTheory.Automorphic.UnitaryAdmissible
