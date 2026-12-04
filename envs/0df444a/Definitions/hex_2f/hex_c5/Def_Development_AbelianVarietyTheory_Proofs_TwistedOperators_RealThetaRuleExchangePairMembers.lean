-- Prove2me | Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:37:29.342749+00:00
-- url     : https://prove2.me/theorems/2fc597b8-8568-5f64-b23b-d1902403f78e
-- title:
--   Real Theta Rule Exchange Pair Members
-- statement:
--   Definitions and structural lemmas for Real Theta Rule Exchange Pair Members, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7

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
namespace GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}
def tr {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (f : FP r s p q →ₗ[ℂ] V2 ⊗[ℂ] V1) : FP p q r s →ₗ[ℂ] V1 ⊗[ℂ] V2 :=
  (TensorProduct.comm ℂ V2 V1).toLinearMap ∘ₗ f ∘ₗ
    (rename (Prod.swap : Ix p q × Ix r s → Ix r s × Ix p q)).toLinearMap
section Tr
variable {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
end Tr
end GlobalTheory.SwapRule
namespace GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}
end GlobalTheory.SwapRule
namespace GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}
end GlobalTheory.SwapRule


