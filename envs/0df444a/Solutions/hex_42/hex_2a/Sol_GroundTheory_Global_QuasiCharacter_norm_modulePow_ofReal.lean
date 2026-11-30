-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.norm_modulePow_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:55.783868+00:00
-- url     : https://prove2.me/submissions/1969cbd5-a5d5-4560-b481-ef00b78f8367

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Theorems.hex_41.hex_0d.Thm_GroundTheory_Global_QuasiCharacter_modulePow_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.QuasiCharacter
variable {K}
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution (σ : ℝ) (c : IdeleClassGroup K) :
    ‖((modulePow (σ : ℂ) c : ℂˣ) : ℂ)‖ = (IdeleClassGroup.ideleModule K c : ℝ) ^ σ := by
  rw [modulePow_apply, ← Complex.ofReal_mul, Complex.norm_exp_ofReal,
    Real.rpow_def_of_pos (IdeleClassGroup.ideleModule K c).2, mul_comm]
end GroundTheory.Global.QuasiCharacter
