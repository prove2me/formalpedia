-- Prove2me | solution 2 for GroundTheory.Global.QuasiCharacter.ofUnitary_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:31:43.471738+00:00
-- url     : https://prove2.me/submissions/6015c6d7-b501-4564-8178-8fee6eddffaf

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
theorem solution (ψ : QuasiCharacter K) : ofUnitary 1 * ψ = ψ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
