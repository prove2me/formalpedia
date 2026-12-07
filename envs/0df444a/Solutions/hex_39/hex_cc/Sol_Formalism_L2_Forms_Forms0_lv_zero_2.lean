-- Prove2me | solution 2 for Formalism.L2.Forms.Forms0.lv_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:12:08.24311+00:00
-- url     : https://prove2.me/submissions/cf3ba209-3a9b-46a0-851d-1f0aac4650cc

import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Forms.Forms0
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u)
theorem solution : T.lv 0 (Nat.zero_le _) rfl = T.lv0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
