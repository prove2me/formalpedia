-- Prove2me | solution 2 for PeterfalviProblem.normOneVal_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:52:19.314526+00:00
-- url     : https://prove2.me/submissions/0102ac63-e70e-4882-ab5f-5d4f4a533d09

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
theorem solution (u : normOneUnits p q) (k : ℕ) :
    normOneVal (u ^ k) = normOneVal u ^ k := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
