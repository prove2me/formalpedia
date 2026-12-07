-- Prove2me | solution 2 for Formalism.L2.Forms.sgTG_fm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:41:26.671893+00:00
-- url     : https://prove2.me/submissions/fee28ec2-e727-494c-b45a-f7edf41ed80a

import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Definitions.hex_0a.hex_43.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwPGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}
theorem solution (u : D.what₂.Word) : sgTG (D.fm u) = sgT u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
