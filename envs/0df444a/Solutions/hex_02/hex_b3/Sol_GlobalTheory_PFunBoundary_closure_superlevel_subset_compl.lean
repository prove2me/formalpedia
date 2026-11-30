-- Prove2me | solution 1 for GlobalTheory.PFunBoundary.closure_superlevel_subset_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:08.403853+00:00
-- url     : https://prove2.me/submissions/573cf91b-8b70-4e46-b191-19100c74b4f9

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fa.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplement
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_PFunBoundary_eventually_normSec_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PFunBoundary
open Filter Topology
namespace GlobalTheory.PFunBoundary
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ a : ℝ, closure {x | x ∈ (boundary σ)ᶜ ∧ -a ≤ pFun Λ σ c x / 2} ⊆ (boundary σ)ᶜ := by
  intro d X _ A m α Λ σ c hB a x0 hx0 hbd
  obtain ⟨-, -, hΛ, hc0, -⟩ := hB
  obtain ⟨i, hi⟩ := hbd
  obtain ⟨hpot, hsec, -, -⟩ := hΛ i
  have hTpos : 0 < Real.exp (2 * a / c) := Real.exp_pos _
  have hev := eventually_normSec_lt A (Λ i) (σ i) hpot hsec hi
    (Real.exp_pos (-Real.exp (2 * a / c)))
  rw [mem_closure_iff_frequently] at hx0
  obtain ⟨z, ⟨hzb, hza⟩, hz⟩ := (hx0.and_eventually hev).exists
  have hne : ∀ k, σ k z z ≠ 0 := fun k hk => hzb ⟨k, hk⟩
  have hpos : ∀ k, 0 < normSec (Λ k) (σ k) z := fun k =>
    mul_pos (norm_pos_iff.2 (hne k)) (Real.exp_pos _)
  have hlog : ∀ k, logNormSec (Λ k) (σ k) z = Real.log (normSec (Λ k) (σ k) z) := fun k => rfl
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hnn : ∀ k, 0 ≤ Real.log (rFun (Λ k) (σ k) z) := by
    intro k
    apply Real.log_nonneg
    have := Real.log_nonpos (hpos k).le ((hΛ k).2.2.2 z)
    simp only [rFun, hlog k]
    linarith
  have hi' : Real.log (normSec (Λ i) (σ i) z) < -Real.exp (2 * a / c) :=
    (Real.log_lt_iff_lt_exp (hpos i)).2 hz
  have hri : Real.exp (2 * a / c) < rFun (Λ i) (σ i) z := by
    simp only [rFun, hlog i]
    linarith [Real.exp_pos 1]
  have hli : 2 * a / c < Real.log (rFun (Λ i) (σ i) z) :=
    (Real.lt_log_iff_exp_lt (hTpos.trans hri)).2 hri
  have hsum : Real.log (rFun (Λ i) (σ i) z) ≤ ∑ k, Real.log (rFun (Λ k) (σ k) z) :=
    Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
  have h2a : 2 * a < (∑ k, Real.log (rFun (Λ k) (σ k) z)) * c :=
    (div_lt_iff₀ hc0).1 (hli.trans_le hsum)
  simp only [pFun] at hza
  nlinarith
end GlobalTheory.PFunBoundary
