-- Prove2me | solution 1 for Nikodym.LowerBound.eventually_between_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:15:27.660937+00:00
-- url     : https://prove2.me/submissions/e9d0b630-abc0-4596-a6d5-6d5c5c3783a1

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_ef.hex_03.Thm_Nikodym_LowerBound_lowerPoly_eval_natCast
import Theorems.hex_fd.hex_e1.Thm_Nikodym_LowerBound_eval_C_mul_choosePoly_natCast
import Theorems.hex_71.hex_6a.Thm_Nikodym_LowerBound_hilbert_eventually_eq_affineHilbertPoly


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    ∀ᶠ t : ℕ in atTop,
      (lowerPoly (quotDim I) e).eval (t : ℚ) ≤ (affineHilbertPoly I).eval (t : ℚ) ∧
        (affineHilbertPoly I).eval (t : ℚ) ≤ (C (Δ : ℚ) * choosePoly (quotDim I)).eval (t : ℚ) := by
  have he : ∀ᶠ t : ℕ in atTop, ∀ i, e i ≤ t := eventually_all.mpr fun i ↦ eventually_ge_atTop _
  filter_upwards [hilbert_eventually_eq_affineHilbertPoly I, hlow, hup, he] with t hp hl hu he
  rw [← hp, lowerPoly_eval_natCast _ _ he, eval_C_mul_choosePoly_natCast]
  exact ⟨Nat.cast_le.mpr hl, Nat.cast_le.mpr hu⟩
end Nikodym.LowerBound
