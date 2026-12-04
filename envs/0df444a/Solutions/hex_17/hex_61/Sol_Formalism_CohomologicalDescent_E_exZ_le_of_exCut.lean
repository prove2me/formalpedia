-- Prove2me | solution 1 for Formalism.CohomologicalDescent.E.exZ_le_of_exCut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:21.330501+00:00
-- url     : https://prove2.me/submissions/3088ab8c-7857-4a77-a39d-f80b46d3136a

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Theorems.hex_11.hex_fc.Thm_Formalism_CohomologicalDescent_E_res_anti_shift
import Theorems.hex_84.hex_52.Thm_Formalism_CohomologicalDescent_E_exZ_rank_le_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
namespace Formalism.CohomologicalDescent.E
theorem _root_.solution (hC : ExCut) (l : ℕ) (hl : l.Prime) (w : ℕ) :
    ∀ (N : ℕ) (lam : ℕ → ℕ), Antitone (res N lam) → ∀ lo : ℤ,
      (∀ a < N, lo ≤ UN N lam a ∧ UN N lam a ≤ lo + (w : ℤ)) →
      LA.exZ N N le_rfl (res N lam) l ≤ N.choose 2 * Nat.log l w := by
  intro N
  induction N with
  | zero =>
    intro lam _ lo _
    rw [exZ_rank_le_one (by norm_num) (res 0 lam) l hl]
    exact Nat.zero_le _
  | succ n ih =>
    intro lam hA lo hb

    have hcut : LA.exZ (n + 1) (n + 1) le_rfl (res (n + 1) lam) l ≤
        LA.exZ 1 1 le_rfl (res 1 lam) l +
          LA.exZ n n le_rfl (res n (fun i => lam (1 + i))) l + 1 * n * Nat.log l w :=
      hC (n + 1) lam hA l hl lo w hb 1 (by omega)
    have h1 : LA.exZ 1 1 le_rfl (res 1 lam) l = 0 := exZ_rank_le_one le_rfl _ l hl
    have hA' : Antitone (res n (fun i => lam (1 + i))) := res_anti_shift (a := 1) hA
    have hb' : ∀ a < n, lo ≤ UN n (fun i => lam (1 + i)) a ∧
        UN n (fun i => lam (1 + i)) a ≤ lo + (w : ℤ) := by
      intro a ha
      have hba := hb (1 + a) (by omega)
      have e : UN n (fun i => lam (1 + i)) a = UN (n + 1) lam (1 + a) := by
        simp only [UN]
        push_cast
        ring
      rw [e]
      exact hba
    have hrest := ih (fun i => lam (1 + i)) hA' lo hb'
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      have h2 := Nat.choose_succ_succ n 1
      rw [Nat.choose_one_right] at h2
      exact h2.trans (Nat.add_comm _ _)
    rw [h1] at hcut
    rw [hch, Nat.add_mul]
    have hstep : 0 + LA.exZ n n le_rfl (res n (fun i => lam (1 + i))) l + 1 * n * Nat.log l w ≤
        n.choose 2 * Nat.log l w + n * Nat.log l w := by
      rw [zero_add, one_mul]
      exact Nat.add_le_add_right hrest _
    exact le_trans hcut hstep
end Formalism.CohomologicalDescent.E
