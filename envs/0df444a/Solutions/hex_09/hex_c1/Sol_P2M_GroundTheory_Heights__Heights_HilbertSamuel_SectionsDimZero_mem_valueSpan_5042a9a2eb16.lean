-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_mem_valueSpan_5042a9a2eb16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:59:36.515322+00:00
-- url     : https://prove2.me/submissions/3c940af1-6d35-4e9c-a311-a9cd1ebc9e4e

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Theorems.hex_2f.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_aeval_monomial_int_2860772d1552
import Theorems.hex_ee.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_monVal_eq_2dea7d30d20e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (d : K → ℕ)
    (m : (Σ k, ι k) →₀ ℕ) (hm : ∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k ≤ d k) :
    monVal (rt y c) m * ∏ k, y ⟨k, c k⟩ ^ d k ∈ valueSpan y d := by
  classical
  set m' : (Σ k, ι k) →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun p => m p + if p.2 = c p.1 then d p.1 - _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m p.1 else 0) with hm'_def
  have hm' : ∀ p, m' p = m p + if p.2 = c p.1 then d p.1 - _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m p.1 else 0 := fun p => by
    simp [hm'_def]
  have hdeg : ∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m' k = d k := by
    intro k
    have h1 : _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m' k = _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k + (d k - _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k) := by
      simp only [_root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg, hm', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := hm k
    omega
  have hextra : ∏ p, rt y c p ^ (if p.2 = c p.1 then d p.1 - _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m p.1 else 0) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    obtain ⟨k, i⟩ := p
    dsimp only
    split_ifs with h
    · subst h
      rw [rt, div_self (hc k), one_pow]
    · exact pow_zero _
  have hval : monVal (rt y c) m' = monVal (rt y c) m := by
    unfold monVal
    simp only [hm', pow_add, Finset.prod_mul_distrib, hextra, mul_one]
  refine Submodule.subset_span ⟨monomial m' 1, ?_, ?_⟩
  · intro e he k
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
    rw [he]
    exact hdeg k
  · rw [aeval_monomial_int, Int.cast_one, one_mul, monVal_eq y c hc, hval]
    simp only [hdeg]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
