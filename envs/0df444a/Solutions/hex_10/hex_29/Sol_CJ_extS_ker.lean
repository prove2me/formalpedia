-- Prove2me | solution 1 for CJ.extS_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:32:03.108946+00:00
-- url     : https://prove2.me/submissions/f9a6248e-cb78-47f8-9b28-fc8da5e8b3da

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_b9.hex_17.Thm_CJ_mem_extS
import Theorems.hex_ce.hex_7e.Thm_PI_CoefExt_coord_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]
namespace CJ
theorem _root_.solution {W₂ : Type} [AddCommGroup W₂] [Module K W₂] (N : W →ₗ[K] W₂) :
    extS L (LinearMap.ker N) = LinearMap.ker (N.baseChange L) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  ext x
  rw [mem_extS b]
  constructor
  · intro h
    rw [LinearMap.mem_ker]
    apply (equivFinsuppOfBasisLeft b).injective
    rw [PI.CoefExt.coord_baseChange, map_zero]
    ext i
    simpa using h i
  · intro h i
    have h2 := congrArg (fun z => equivFinsuppOfBasisLeft b z i) (LinearMap.mem_ker.mp h)
    simp only [PI.CoefExt.coord_baseChange, Finsupp.mapRange_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h2
    exact h2
end CJ
