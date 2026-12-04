-- Prove2me | solution 1 for GlobalTheory.FunObj.card_Ms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:16:07.176149+00:00
-- url     : https://prove2.me/submissions/19672622-dc63-478c-b0c6-0e586e5b209a

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_5a.hex_7f.Thm_GlobalTheory_FunObj_num_e_lt
import Theorems.hex_e2.hex_08.Thm_GlobalTheory_FunObj_blockM_bd
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution : ((Icc 1 (Γ).m).biUnion (Γ).blockM).card = D.R.m * D.R.t := by
  rw [card_biUnion]
  · have : ∀ u ∈ Icc 1 (Γ).m, ((Γ).blockM u).card = D.R.t := fun u _ => card_block _ _
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, smul_eq_mul]
    rfl
  · intro i hi j hj hij
    have hi := mem_Icc.1 hi
    have hj := mem_Icc.1 hj
    have ht : (0 : ℚ) ≤ D.R.t := by positivity
    refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨a1, a2⟩ := blockM_bd D C τ h1
    obtain ⟨b1, b2⟩ := blockM_bd D C τ h2
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [num_e_lt D C τ hi.1 h hj.2]
    · linarith [num_e_lt D C τ hj.1 h hi.2]
end GlobalTheory.FunObj
