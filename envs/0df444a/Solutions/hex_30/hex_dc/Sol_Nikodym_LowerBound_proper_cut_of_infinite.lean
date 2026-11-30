-- Prove2me | solution 1 for Nikodym.LowerBound.proper_cut_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:59.593623+00:00
-- url     : https://prove2.me/submissions/b7aa5be1-3de5-4da6-a5f6-22e8fb3b6b39

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Theorems.hex_a3.hex_aa.Thm_Nikodym_LowerBound_coeff_quotDim_affineHilbertPoly
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup
import Theorems.hex_71.hex_6a.Thm_Nikodym_LowerBound_hilbert_eventually_eq_affineHilbertPoly
import Theorems.hex_8e.hex_b1.Thm_Nikodym_LowerBound_homHilbert_homogenization
import Theorems.hex_7b.hex_8f.Thm_Nikodym_LowerBound_homogenization_injective
import Theorems.hex_f2.hex_ce.Thm_Nikodym_LowerBound_homogenization_isHomogeneous
import Theorems.hex_48.hex_12.Thm_Nikodym_LowerBound_homogenization_mono
import Theorems.hex_78.hex_ea.Thm_Nikodym_LowerBound_homogenizeTo_mem_homogenization_iff
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_74.hex_0d.Thm_Nikodym_LowerBound_map_dehom_homogenization
import Theorems.hex_91.hex_63.Thm_Nikodym_LowerBound_quotDim_add_one_of_mem_minimalPrimes_sup
import Theorems.hex_c2.hex_64.Thm_Nikodym_LowerBound_quotDim_homogenization
import Theorems.hex_55.hex_3d.Thm_Nikodym_LowerBound_sum_coeff_le_of_components
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
set_option linter.unusedVariables false
open scoped Classical
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] (hF : DegreeFacts K d)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] (hk : 2 ≤ quotDim I)
    (g : MvPolynomial (Fin d) K) (T : ℕ) (hg : g ∉ I) (hT : g.totalDegree ≤ T)
    (hne : I ⊔ Ideal.span {g} ≠ ⊤) :
    (∀ J ∈ (I ⊔ Ideal.span {g}).minimalPrimes, 0 < degree J) ∧
    ∑ J ∈ (finite_minimalPrimes_sup K I g).toFinset, degree J ≤ T * degree I := by
  refine ⟨fun J hJ ↦ hF.degree_pos J hJ.1.1, ?_⟩
  set S := (finite_minimalPrimes_sup K I g).toFinset
  have hmem : ∀ J, J ∈ S ↔ J ∈ (I ⊔ Ideal.span {g}).minimalPrimes := fun J ↦
    Set.Finite.mem_toFinset _
  -- the dimension `k = n + 1` with `n ≥ 1`
  obtain ⟨n, hn⟩ : ∃ n, quotDim I = n + 1 := ⟨quotDim I - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hdimJ : ∀ J ∈ S, quotDim J = n := fun J hJ ↦ by
    have := quotDim_add_one_of_mem_minimalPrimes_sup hg ((hmem J).mp hJ)
    omega
  -- the homogenized data
  set e := g.totalDegree
  set G := homogenizeTo e g with hG
  have hGh : G.IsHomogeneous e := isHomogeneous_homogenizeTo le_rfl
  have hGQ : G ∉ homogenization I := by
    rw [hG, homogenizeTo_mem_homogenization_iff le_rfl]
    exact hg
  have hdim₀ : quotDim (homogenization I) = n + 2 := by rw [quotDim_homogenization, hn]
  have hp₀ : ∀ᶠ t : ℕ in atTop,
      (homHilbert (homogenization I) t : ℚ) = (affineHilbertPoly I).eval (t : ℚ) := by
    simpa only [homHilbert_homogenization] using hilbert_eventually_eq_affineHilbertPoly I
  have hd₀ : (affineHilbertPoly I).natDegree ≤ n + 1 := by
    rw [hF.natDegree_affineHilbertPoly I ‹_›, hn]
  have h𝒬 : ∀ Q ∈ S.image homogenization, Q.IsPrime ∧
      Q.IsHomogeneous (homogeneousSubmodule (Fin (d + 1)) K) ∧ quotDim Q = n + 1 ∧
      homogenization I ⊔ Ideal.span {G} ≤ Q := by
    intro Q hQ
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hQ
    have hJ' := (hmem J).mp hJ
    haveI : J.IsPrime := hJ'.1.1
    refine ⟨inferInstance, homogenization_isHomogeneous J, ?_, ?_⟩
    · rw [quotDim_homogenization, hdimJ J hJ]
    · refine sup_le (homogenization_mono (le_sup_left.trans hJ'.1.2)) ?_
      rw [Ideal.span_singleton_le_iff_mem, hG, homogenizeTo_mem_homogenization_iff le_rfl]
      exact hJ'.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
  have hp : ∀ Q ∈ S.image homogenization, ∀ᶠ t : ℕ in atTop,
      (homHilbert Q t : ℚ) = (affineHilbertPoly (Q.map dehom)).eval (t : ℚ) := by
    intro Q hQ
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [map_dehom_homogenization]
    simpa only [homHilbert_homogenization] using hilbert_eventually_eq_affineHilbertPoly J
  have hd : ∀ Q ∈ S.image homogenization, (affineHilbertPoly (Q.map dehom)).natDegree ≤ n := by
    intro Q hQ
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hQ
    rw [map_dehom_homogenization, hF.natDegree_affineHilbertPoly J ((hmem J).mp hJ).1.1,
      hdimJ J hJ]
  -- apply B02
  have key := sum_coeff_le_of_components hn1 (homogenization_isHomogeneous I) hdim₀ hGh hGQ
    (S.image homogenization) h𝒬 hp₀ hd₀ (p := fun Q ↦ affineHilbertPoly (Q.map dehom)) hp hd
  rw [Finset.sum_image fun _ _ _ _ h ↦ homogenization_injective h] at key
  -- identify both sides
  have hL : ∑ J ∈ S, (affineHilbertPoly ((homogenization J).map dehom)).coeff n =
      (∑ J ∈ S, (degree J : ℚ)) / (n.factorial : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    haveI : J.IsPrime := ((hmem J).mp hJ).1.1
    rw [map_dehom_homogenization, ← hdimJ J hJ, coeff_quotDim_affineHilbertPoly hF J]
  have hR : (affineHilbertPoly I).coeff (n + 1) = (degree I : ℚ) / ((n + 1).factorial : ℚ) := by
    rw [← hn, coeff_quotDim_affineHilbertPoly hF I]
  rw [hL, hR, Nat.factorial_succ] at key
  -- clear denominators
  have hnf : (0 : ℚ) < n.factorial := by positivity
  have h1 : (∑ J ∈ S, (degree J : ℚ)) ≤ e * degree I := by
    rw [div_le_iff₀ hnf] at key
    have hfac : ((n + 1) * n.factorial : ℕ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      push_cast; ring
    have h2 : (e : ℚ) * ((n : ℚ) + 1) * ((degree I : ℚ) / (((n : ℚ) + 1) * (n.factorial : ℚ))) *
        (n.factorial : ℚ) = e * degree I := by
      field_simp
    rwa [hfac, h2] at key
  have h2 : ∑ J ∈ S, degree J ≤ e * degree I := by exact_mod_cast h1
  exact h2.trans (Nat.mul_le_mul_right _ hT)
end Nikodym.LowerBound
