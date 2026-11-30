-- Prove2me | solution 1 for Auto.aux_mean_maxUpTo_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:21:15.321181+00:00
-- url     : https://prove2.me/submissions/1940744d-ea9d-46f7-9e00-935c5830c6ac

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (h : ∀ n : ℕ, n ≤ N → f n < B) :
    aux_maxUpTo f N < B := by
  unfold aux_maxUpTo
  apply (Finset.max'_lt_iff _ _).mpr
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
  exact h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
end Auto
