-- Prove2me | solution 1 for GlobalTheory.FlatAnalytic.flat_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:44.673841+00:00
-- url     : https://prove2.me/submissions/4cc59245-eeca-4254-ab2b-866872bbe549

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalytic
import Theorems.hex_32.hex_80.Thm_GlobalTheory_FlatAnalytic_inv_analyticAt
import Theorems.hex_5d.hex_30.Thm_GlobalTheory_FlatAnalytic_entry_analyticAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatAnalytic
namespace GlobalTheory.FlatAnalytic
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) :
    AnalyticOnNhd ℝ (flat τ) (cov B g) ∧
      AnalyticOnNhd ℝ (fun Q : E × Fl g => per (τ Q.1) Q.2) (B ×ˢ Set.univ) := by
  constructor
  · intro P hP
    have hb : P.1 ∈ B := hP.1
    have hτe : ∀ i j, AnalyticAt ℝ (fun Q : Pt E g => τ Q.1 i j) P := fun i j =>
      (entry_analyticAt hτ hb i j).comp analyticAt_fst
    have hA : ∀ i j, AnalyticAt ℝ (fun Q : Pt E g => (τ Q.1).map Complex.im i j) P := fun i j =>
      (Complex.imCLM.analyticAt _).comp (hτe i j)
    have hR : ∀ i j, AnalyticAt ℝ (fun Q : Pt E g => (τ Q.1).map Complex.re i j) P := fun i j =>
      (Complex.reCLM.analyticAt _).comp (hτe i j)
    have hd : ((τ P.1).map Complex.im).det ≠ 0 := ((hτ.2.2 _ hb).2.det_pos).ne'
    have hI : ∀ i j, AnalyticAt ℝ (fun Q : Pt E g => ((τ Q.1).map Complex.im)⁻¹ i j) P :=
      inv_analyticAt hA hd
    have hzi : ∀ j, AnalyticAt ℝ (fun Q : Pt E g => (Q.2 j).im) P := fun j =>
      ((Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ E (Fin g → ℂ)))).analyticAt P)
    have hzr : ∀ j, AnalyticAt ℝ (fun Q : Pt E g => (Q.2 j).re) P := fun j =>
      ((Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ E (Fin g → ℂ)))).analyticAt P)
    refine analyticAt_pi_iff.2 fun k => ?_
    rcases k with i | i
    · simp only [flat, flatOf, Sum.elim_inl, Matrix.vecMul, dotProduct]
      fun_prop
    · simp only [flat, flatOf, Sum.elim_inr, Matrix.vecMul, dotProduct, Pi.sub_apply]
      fun_prop
  · intro Q hQ
    have hb : Q.1 ∈ B := hQ.1
    have hτe : ∀ i j, AnalyticAt ℝ (fun Q : E × Fl g => τ Q.1 i j) Q := fun i j =>
      (entry_analyticAt hτ hb i j).comp analyticAt_fst
    have hx : ∀ k, AnalyticAt ℝ (fun Q : E × Fl g => ((Q.2 k : ℝ) : ℂ)) Q := fun k =>
      ((Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => ℝ) k).comp
        (ContinuousLinearMap.snd ℝ E (Fl g)))).analyticAt Q)
    refine analyticAt_pi_iff.2 fun i => ?_
    have ht : ∀ j, AnalyticAt ℝ (fun Q : E × Fl g => ((Q.2 (Sum.inl j) : ℝ) : ℂ) * τ Q.1 j i) Q :=
      fun j => (hx _).mul (hτe j i)
    simp only [per, Pi.add_apply, Matrix.vecMul, dotProduct]
    exact (Finset.analyticAt_fun_sum _ fun j _ => ht j).add (hx _)
end GlobalTheory.FlatAnalytic
