-- Prove2me | Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:49:01.808181+00:00
-- url     : https://prove2.me/theorems/8b23cfc9-309d-445c-a642-0961acf93e0c
-- title:
--   Differential Operator Depth Le Divided Power Content
-- statement:
--   Definitions and structural lemmas for Differential Operator Depth Le Divided Power Content, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContent.lean

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_3b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualStatement
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply


set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
namespace GlobalTheory.FGDepth.DepthLeContent
noncomputable section
section Lead
variable {S τ : Type} [CommRing S]
def Near (k n : ℕ) (P Q : MvPowerSeries τ S) : Prop :=
  (n : ℕ∞) ≤ P.order ∧ (n : ℕ∞) ≤ Q.order ∧ ((k + n : ℕ) : ℕ∞) ≤ (P - Q).order + 1
theorem Near.one (k : ℕ) : Near k 0 (1 : MvPowerSeries τ S) 1 := by
  simp [Near]
theorem Near.mul {k n m : ℕ} {P Q P' Q' : MvPowerSeries τ S} (h : Near k n P Q)
    (h' : Near k m P' Q') : Near k (n + m) (P * P') (Q * Q') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · push_cast; exact (add_le_add h1 h1').trans le_order_mul
  · push_cast; exact (add_le_add h2 h2').trans le_order_mul
  · have e : P * P' - Q * Q' = P * (P' - Q') + (P - Q) * Q' := by ring
    rw [e]
    refine le_trans ?_ (add_le_add_left min_order_le_add 1)
    rw [← min_add_add_right]
    refine le_min ?_ ?_
    · refine le_trans ?_ (add_le_add_left le_order_mul 1)
      rw [add_assoc]
      refine le_trans (le_of_eq ?_) (add_le_add h1 h3')
      push_cast; ring
    · refine le_trans ?_ (add_le_add_left le_order_mul 1)
      rw [add_right_comm]
      refine le_trans (le_of_eq ?_) (add_le_add h3 h2')
      push_cast; ring
theorem Near.prod {σ : Type} {k : ℕ} {a b : σ → MvPowerSeries τ S}
    (h : ∀ s, Near k 1 (a s) (b s)) (d : σ →₀ ℕ) :
    Near k d.degree (d.prod fun s e => a s ^ e) (d.prod fun s e => b s ^ e) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa using Near.one k
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.prod_add_index' (by simp) (by simp [pow_add]), map_add]
    exact hf.mul hg
  | single s n =>
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.degree_single]
    induction n with
    | zero => simpa using Near.one k
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul (h s)
end Lead
section Int
variable {C : Type} [Field C] (v : AddValuation C (WithTop ℝ))
theorem isInt_mul {τ : Type} {f g : MvPowerSeries τ C} (hf : MvIsInt v f) (hg : MvIsInt v g) :
    MvIsInt v (f * g) := by
  classical
  intro α
  unfold IsIntV
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => 0 ≤ v x)
    (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b)) (by simp) ?_
  intro p _
  rw [v.map_mul]
  exact add_nonneg (hf _) (hg _)
open Classical in

def intSub (τ : Type) : Subring (MvPowerSeries τ C) where
  carrier := {f | MvIsInt v f}
  mul_mem' := isInt_mul v
  one_mem' := by
    classical
    intro α; unfold IsIntV; rw [coeff_one]; split_ifs <;> simp
  add_mem' := by
    intro f g hf hg α; unfold IsIntV; rw [map_add]
    exact le_trans (le_min (hf α) (hg α)) (v.map_add _ _)
  zero_mem' := by intro α; unfold IsIntV; simp
  neg_mem' := by intro f hf α; unfold IsIntV; rw [map_neg, v.map_neg]; exact hf α
end Int
end
end GlobalTheory.FGDepth.DepthLeContent


