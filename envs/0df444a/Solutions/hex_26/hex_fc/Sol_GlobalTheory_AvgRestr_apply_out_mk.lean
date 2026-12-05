-- Prove2me | solution 1 for GlobalTheory.AvgRestr.apply_out_mk
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:13:16.103503+00:00
-- url     : https://prove2.me/submissions/98eae31d-07fd-4332-9e5c-b7dbc290ecaa

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageRestrictedProductMaxCompactProd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.AvgRestr
theorem solution {G : Type} [Group G] (u : G → ℂ) (x : G) :
    u ((QuotientGroup.mk x : G ⧸ rStab u).out) = u x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (rStab u) x
  rw [hk]
  exact k.2 x
