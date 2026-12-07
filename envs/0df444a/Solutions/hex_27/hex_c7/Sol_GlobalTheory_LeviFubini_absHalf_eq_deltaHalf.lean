-- Prove2me | solution 1 for GlobalTheory.LeviFubini.absHalf_eq_deltaHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:21:15.945734+00:00
-- url     : https://prove2.me/submissions/9a1d41f7-d08c-49a8-9c0f-74ef4c7ed902

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumParabolicQuotientFubini
import Definitions.hex_5f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusHalfLeviAbsDetStatement
import Definitions.hex_01.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqFiniteLevelSuStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviProjectionMaximalCompact
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOneStatement
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsCompactIsOpen
import Definitions.hex_55.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactIntegralMatrixAddSubgroup
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_cd.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEqStatement
import Definitions.hex_32.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpParabEqLevOpCt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_44.hex_1a.Thm_GlobalTheory_T_modulus_half_levi_abs_det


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
noncomputable section
open GlobalTheory GlobalTheory.LeviFubini
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.LeviFubini
theorem _root_.solution {a b : ℕ} (w : Pl E) (m : GLw a w × GLw b w) :
    absHalf w (m.1.val.det ^ b / m.2.val.det ^ a) =
      (GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin a) (Fin b))
        (GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin a) (Fin b) m) : ℂ) := GlobalTheory.T.modulus_half_levi_abs_det E a b w m
end GlobalTheory.LeviFubini
