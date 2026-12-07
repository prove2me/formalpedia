-- Prove2me | solution 2 for Formalism.L2.Col.add_sum_replicate_eq_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:54.171981+00:00
-- url     : https://prove2.me/submissions/a18cd01e-efec-469a-b583-b3f5a4a067ee

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset IsDedekindDomain NumberField
open Formalism Formalism.L2 Formalism.L2.Col
theorem solution (r t j : ℕ) : r + (List.replicate j t).sum = r + j * t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
