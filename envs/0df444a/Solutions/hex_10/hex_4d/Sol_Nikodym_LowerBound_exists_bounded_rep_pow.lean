-- Prove2me | solution 1 for Nikodym.LowerBound.exists_bounded_rep_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:32:57.952825+00:00
-- url     : https://prove2.me/submissions/4e82d8e7-d5d9-4df4-b20a-eeeaa4738fed

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_3d.hex_b5.Thm_Nikodym_LowerBound_exists_bounded_rep_one
import Theorems.hex_db.hex_80.Thm_Nikodym_LowerBound_totalDegree_le_of_mem_range_Z_pow
import Theorems.hex_6e.hex_81.Thm_P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (n : ℕ) {j : MvPolynomial (Fin d) K} (hj : j ∈ gridIdeal g ^ n) :
    ∃ j' ∈ restrictTotalDegree (Fin d) K (q * n + d * (q - 1)),
      j - j' ∈ gridIdeal g ^ (n + 1) := by
  have hpow : gridIdeal g ^ n = Ideal.span (Set.range (Z g) ^ n) := Submodule.span_pow _ n
  rw [hpow] at hj
  have key : ∀ h : MvPolynomial (Fin d) K,
      ∃ j' ∈ restrictTotalDegree (Fin d) K (q * n + d * (q - 1)),
        h * j - j' ∈ gridIdeal g ^ (n + 1) := by
    induction hj using Submodule.span_induction with
    | mem p hp =>
      intro h
      obtain ⟨h', hh', hmem⟩ := exists_bounded_rep_one hg hdeg hq h
      have hpJ : p ∈ gridIdeal g ^ n := hpow ▸ Ideal.subset_span hp
      refine ⟨h' * p, ?_, ?_⟩
      · rw [add_comm]
        exact mul_mem_restrictTotalDegree' hh' (totalDegree_le_of_mem_range_Z_pow hdeg n p hp)
      · rw [← sub_mul, pow_succ']
        exact Ideal.mul_mem_mul hmem hpJ
    | zero =>
      intro h
      exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      intro h
      obtain ⟨jx, hjx, hx'⟩ := hx h
      obtain ⟨jy, hjy, hy'⟩ := hy h
      refine ⟨jx + jy, Submodule.add_mem _ hjx hjy, ?_⟩
      rw [mul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx' hy'
    | smul a x _ hx =>
      intro h
      obtain ⟨j', hj', hx'⟩ := hx (h * a)
      refine ⟨j', hj', ?_⟩
      rwa [smul_eq_mul, ← mul_assoc]
  simpa using key 1
end Nikodym.LowerBound
