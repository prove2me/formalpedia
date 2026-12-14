-- Prove2me | solution 3 for Formalism.L2.SG.Pf.unitaryCongruence.fmat_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:12:03.7333+00:00
-- url     : https://prove2.me/submissions/22c6426d-4474-4932-98b2-dcee52783319

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
theorem solution (x y : I.Gf) : I.fmat (x * y) = I.fmat x * I.fmat y := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp) | (field_simp; first | ring | simp_all) | grind | aesop
