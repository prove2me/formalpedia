-- Prove2me | solution 1 for GlobalTheory.T.determinant_induced_irreducible_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:50.952053+00:00
-- url     : https://prove2.me/submissions/38c5d9ff-1e8c-46a6-b72c-b1652604e3bc

import Mathlib
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIrreducibleAdmissible
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_2c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIrreducibleAdmissibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_65.hex_21.Thm_GlobalTheory_ThK_MidJac_detInd_irreducible_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x x' : ℕ) (α β : kˣ →* ℂˣ), GlobalTheory.KSplit.IsSmU α → GlobalTheory.KSplit.IsSmU β →
    (GlobalTheory.ThK.MidJac.detInd x x' α β).IsIrreducible ∧ GlobalTheory.PRep.IsAdmissible (GlobalTheory.ThK.MidJac.detInd x x' α β) := by
  first | exact @GlobalTheory.ThK.MidJac.detInd_irreducible_admissible | exact GlobalTheory.ThK.MidJac.detInd_irreducible_admissible | (intros; apply GlobalTheory.ThK.MidJac.detInd_irreducible_admissible <;> assumption)
end _root_.GlobalTheory.T
