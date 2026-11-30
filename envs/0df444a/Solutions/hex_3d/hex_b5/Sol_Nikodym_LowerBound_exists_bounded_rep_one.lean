-- Prove2me | solution 1 for Nikodym.LowerBound.exists_bounded_rep_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:25:15.389138+00:00
-- url     : https://prove2.me/submissions/7c9401b3-4c03-4d3e-9208-6e416dd18ddd

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_2d.hex_3f.Thm_Nikodym_LowerBound_Z_mem_gridIdeal
import Theorems.hex_00.hex_76.Thm_Nikodym_LowerBound_totalDegree_Z_sub_X_pow_lt
import Theorems.hex_76.hex_48.Thm_Nikodym_LowerBound_degree_le_of_forall_lt
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
import Theorems.hex_c2.hex_5e.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff_forall_support
import Theorems.hex_69.hex_d0.Thm_Nikodym_LowerBound_monomial_mem_restrictTotalDegree
import Theorems.hex_ff.hex_db.Thm_Nikodym_LowerBound_restrictTotalDegree_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (f : MvPolynomial (Fin d) K) :
    ∃ f' ∈ restrictTotalDegree (Fin d) K (d * (q - 1)), f - f' ∈ gridIdeal g := by
  classical
  -- the `K`-submodule of polynomials admitting a bounded representative
  set S : Submodule K (MvPolynomial (Fin d) K) :=
    restrictTotalDegree (Fin d) K (d * (q - 1)) ⊔ (gridIdeal g).restrictScalars K with hS
  have hS_iff : ∀ p, p ∈ S ↔ ∃ f' ∈ restrictTotalDegree (Fin d) K (d * (q - 1)),
      p - f' ∈ gridIdeal g := by
    intro p
    rw [hS, Submodule.mem_sup]
    constructor
    · rintro ⟨f', hf', j, hj, rfl⟩
      exact ⟨f', hf', by simpa using hj⟩
    · rintro ⟨f', hf', hj⟩
      exact ⟨f', hf', p - f', hj, by ring⟩
  have hRTD : ∀ n, ∀ p ∈ restrictTotalDegree (Fin d) K n, p ∈ S := by
    intro n
    induction n with
    | zero =>
      intro p hp
      exact Submodule.mem_sup_left (restrictTotalDegree_mono (Nat.zero_le _) hp)
    | succ n ih =>
      intro p hp
      rw [mem_restrictTotalDegree_iff_forall_support] at hp
      rw [p.as_sum]
      refine Submodule.sum_mem _ fun α hα ↦ ?_
      have hαn := hp α hα
      by_cases hle : α.degree ≤ n
      · exact ih _ (monomial_mem_restrictTotalDegree hle _)
      by_cases hlt : ∀ i, α i < q
      · exact Submodule.mem_sup_left
          (monomial_mem_restrictTotalDegree (degree_le_of_forall_lt hlt) _)
      push Not at hlt
      obtain ⟨i, hi⟩ := hlt
      set β : Fin d →₀ ℕ := α - Finsupp.single i q with hβ
      have hβα : β + Finsupp.single i q = α := by
        rw [hβ, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
      have hβdeg : β.degree + q = α.degree := by
        rw [← hβα, map_add, Finsupp.degree_single]
      have hsplit : monomial α (coeff α p) =
          monomial β (coeff α p) * Z g i - monomial β (coeff α p) * (Z g i - X i ^ q) := by
        rw [mul_sub, sub_sub_cancel, X_pow_eq_monomial, monomial_mul, mul_one, hβα]
      rw [hsplit]
      refine Submodule.sub_mem _ (Submodule.mem_sup_right ?_) (ih _ ?_)
      · exact Ideal.mul_mem_left _ _ (Z_mem_gridIdeal g i)
      · rw [mem_restrictTotalDegree_iff]
        have h1 := totalDegree_mul (monomial β (coeff α p)) (Z g i - X i ^ q)
        have h2 : (monomial β (coeff α p)).totalDegree ≤ β.degree :=
          totalDegree_monomial_le β (coeff α p)
        have h3 := totalDegree_Z_sub_X_pow_lt hg hdeg hq i
        omega
  exact (hS_iff f).mp (hRTD _ f (mem_restrictTotalDegree_iff.mpr le_rfl))
end Nikodym.LowerBound
