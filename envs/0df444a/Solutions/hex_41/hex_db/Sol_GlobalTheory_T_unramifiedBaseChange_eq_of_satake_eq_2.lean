-- Prove2me | solution 2 for GlobalTheory.T.unramifiedBaseChange_eq_of_satake_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:49.267024+00:00
-- url     : https://prove2.me/submissions/462b4b20-4336-4d51-a9c4-c8f28a743a37

import Mathlib
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEqStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_11.hex_ea.Thm_GlobalTheory_SatBcInj_bcParam_eq_ubc_of_satU_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ), Formalism.UG.IsUnramInv ϖ σ q → ∀ (α : Fin (n / 2) → ℂˣ) (α₀ : Fin (n / 2) → ℂ), (∀ (d : Fin n → ℤ) (t : Formalism.UG.GU σ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) → Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) (fun i => (α i : ℂ)) = Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) α₀) → (GlobalTheory.LGrp.bcParam n α).map (fun a : ℂˣ => (a : ℂ)) = ubc n (Finset.univ.val.map α₀) := by
  first | exact @GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq | exact GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq | (intros; apply GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq <;> assumption)
end _root_.GlobalTheory.T
