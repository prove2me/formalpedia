-- Prove2me | solution 1 for GlobalTheory.ScalarAcyc.torus_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:52.131335+00:00
-- url     : https://prove2.me/submissions/76fd42a2-6cdf-4a21-b479-58da59c0c384

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTwoImQuadNonneg
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_ScalarAcyc_fundDomain
import Theorems.hex_5f.hex_e8.Thm_GlobalTheory_ScalarAcyc_integral_fderiv_eq_zero
import Theorems.hex_6e.hex_a2.Thm_GlobalTheory_ScalarAcyc_eq_zero_of_integral
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScalarAcyc
namespace GlobalTheory.ScalarAcyc
theorem _root_.solution {g : ℕ} {ι : Type} [Fintype ι] (M : Submodule ℤ (Fl g)) (hM : IsLat M)
    (F : ι → Fl g → ℂ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hper : ∀ i, ∀ l ∈ M, ∀ x, F i (x + l) = F i x) (y : ι → Fl g) (q : Fl g → ℝ)
    (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x)
    (hqF : ∀ x, (q x : ℂ) = ∑ i, fderiv ℝ (F i) x (y i)) (x : Fl g) : q x = 0 := by
  obtain ⟨D, hDm, hDb, hD⟩ := fundDomain M hM
  have hcomp : IsCompact (closure D) := hDb.isCompact_closure
  have hint : ∀ i, IntegrableOn (fun x => fderiv ℝ (F i) x (y i)) D := fun i =>
    (((((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn).integrableOn_compact
      hcomp).mono_set subset_closure
  have hqper : ∀ l ∈ M, ∀ x, q (x + l) = q x := by
    intro l hl x
    have hfd : ∀ i, fderiv ℝ (F i) (x + l) = fderiv ℝ (F i) x := by
      intro i
      have : (fun x' => F i (x' + l)) = F i := funext fun x' => hper i l hl x'
      rw [← fderiv_comp_add_right, this]
    have h1 := hqF (x + l)
    have h2 := hqF x
    simp only [hfd] at h1
    exact_mod_cast h1.trans h2.symm
  have hqi : IntegrableOn q D := (hq.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have h0 : ∫ x in D, q x = 0 := by
    have : ((∫ x in D, q x : ℝ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal]
      simp_rw [hqF]
      rw [integral_finset_sum _ fun i _ => hint i]
      exact Finset.sum_eq_zero fun i _ =>
        integral_fderiv_eq_zero M D hDm hDb hD (F i) (hF i) (hper i) (y i)
    exact_mod_cast this
  exact eq_zero_of_integral M hM D hDm hD q hq hq0 hqper hqi h0 x
end GlobalTheory.ScalarAcyc
