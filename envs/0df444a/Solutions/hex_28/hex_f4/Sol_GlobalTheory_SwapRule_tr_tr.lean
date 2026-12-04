-- Prove2me | solution 1 for GlobalTheory.SwapRule.tr_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:06:22.501507+00:00
-- url     : https://prove2.me/submissions/d2d54c19-291e-4fdf-9363-bff35c9a0698

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
import Theorems.hex_4f.hex_89.Thm_GlobalTheory_SwapRule_rename_swap_swap
import Theorems.hex_1f.hex_c7.Thm_P2M_GlobalTheory_SwapRule_comm_comm__cdb55b717a23
import Theorems.hex_87.hex_4f.Thm_GlobalTheory_SwapRule_tr_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}
variable {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
namespace GlobalTheory.SwapRule
theorem _root_.solution (f : FP r s p q →ₗ[ℂ] V2 ⊗[ℂ] V1) : tr (tr f) = f := by
  refine LinearMap.ext fun P => ?_
  rw [tr_apply, tr_apply, rename_swap_swap, comm_comm']
end GlobalTheory.SwapRule
