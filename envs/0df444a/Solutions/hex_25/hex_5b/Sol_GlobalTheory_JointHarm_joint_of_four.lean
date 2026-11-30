-- Prove2me | solution 1 for GlobalTheory.JointHarm.joint_of_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:34:05.683671+00:00
-- url     : https://prove2.me/submissions/43203292-a83a-4058-99fc-f9c52b9adb6a

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_15.hex_5c.Thm_GlobalTheory_JointHarm_IsSide_of_sep
import Theorems.hex_fd.hex_c3.Thm_GlobalTheory_JointHarm_blockHW_rv_iff
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_JointHarm_isSide_one
import Theorems.hex_5f.hex_12.Thm_GlobalTheory_JointHarm_isSide_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution {μ : Ix p q → ℚ} {μ' : Ix r s → ℚ} {α β γ δ : ℕ → ℕ} {P : Pol p q r s}
    (h : ShapeData μ μ' α β γ δ) (h4 : FourHW α β γ δ P) : P ∈ jointHW μ μ' := by
  obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨A, B, C, D⟩ := h4
  rw [blockHW_rv_iff] at B D
  obtain ⟨u1, u2⟩ := isSide_one.of_sep a1 a2 a5 a6 ⟨A.2.2.2, B.2.2.2, A.2.1, B.2.1⟩
    ⟨C.2.2.2, D.2.2.2, C.2.1, D.2.1⟩
  obtain ⟨v1, v2⟩ := isSide_two.of_sep a3 a4 a7 a8 ⟨A.2.2.1, D.2.2.1, A.1, D.1⟩
    ⟨C.2.2.1, B.2.2.1, C.1, B.1⟩
  exact ⟨⟨u1, v1⟩, v2, u2⟩
end GlobalTheory.JointHarm
