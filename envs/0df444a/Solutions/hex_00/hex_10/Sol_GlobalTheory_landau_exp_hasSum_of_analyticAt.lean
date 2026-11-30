-- Prove2me | solution 1 for GlobalTheory.landau_exp_hasSum_of_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:05.035051+00:00
-- url     : https://prove2.me/submissions/3cb0ac0f-1032-4066-8d79-d92a15f950bc

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
import Theorems.hex_48.hex_bb.Thm_GlobalTheory_landau_hasSum_of_analyticAt
import Theorems.hex_7d.hex_a1.Thm_GlobalTheory_hasSum_tuple_prod_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (ι : Type) (a l : ι → ℝ) (x₀ x₁ : ℝ) (G : ℂ → ℂ)
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) (hx : x₀ < x₁)
    (hG : ∀ x : ℝ, x₀ < x → AnalyticAt ℂ G (x : ℂ))
    (h : ∀ x : ℝ, x₁ < x → ∃ g : ℂ,
      HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * x)) g ∧ G x = Complex.exp g) :
    ∀ x : ℝ, x₀ < x → ∃ g : ℂ,
      HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * x)) g ∧ G x = Complex.exp g := by
  have alg : ∀ (x : ℂ) (p : Σ n : ℕ, Fin n → ι),
      (((∏ k, a (p.2 k)) / (p.1.factorial : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((∑ k, l (p.2 k) : ℝ) : ℂ) * x)
      = (∏ k, (a (p.2 k) : ℂ) * Complex.exp (-(l (p.2 k) : ℂ) * x)) / (p.1.factorial : ℂ) := by
    intro x p
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
    ring
  have key := landau_hasSum_of_analyticAt (Σ n : ℕ, Fin n → ι)
    (fun p => (∏ k, a (p.2 k)) / (p.1.factorial : ℝ)) (fun p => ∑ k, l (p.2 k)) x₀ x₁ G
    (fun p => div_nonneg (Finset.prod_nonneg fun k _ => ha _) (Nat.cast_nonneg _))
    (fun p => Finset.sum_nonneg fun k _ => hl _) hx hG (by
      intro x hx1
      obtain ⟨g, hg, hGx⟩ := h x hx1
      rw [hGx]
      convert hasSum_tuple_prod_exp _ g hg using 1
      funext p
      exact alg _ p)
  intro x hx0
  have hk := key x hx0
  have hinj : Function.Injective (fun i : ι => (⟨1, fun _ => i⟩ : Σ n : ℕ, Fin n → ι)) := by
    intro i j hij
    have := eq_of_heq (Sigma.mk.inj hij).2
    exact congrFun this 0
  have hs : Summable (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * x)) := by
    have := hk.summable.comp_injective hinj
    refine this.congr fun i => ?_
    simp
  refine ⟨_, hs.hasSum, ?_⟩
  refine hk.unique ?_
  convert hasSum_tuple_prod_exp _ _ hs.hasSum using 1
  funext p
  exact alg _ p
end GlobalTheory
