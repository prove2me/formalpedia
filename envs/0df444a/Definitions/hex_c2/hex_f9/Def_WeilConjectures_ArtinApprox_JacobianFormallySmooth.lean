-- Prove2me | Definitions.hex_c2.hex_f9.Def_WeilConjectures_ArtinApprox_JacobianFormallySmooth
-- name    : WeilConjectures_ArtinApprox_JacobianFormallySmooth
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:40.303791+00:00
-- url     : https://prove2.me/theorems/c2f9cde8-22ce-5a32-a8ed-9c51c984966e
-- title:
--   The jacobian criterion at a prime with formally smooth residue field
-- statement:
--   Let $P$ be a prime of $K[x]$ with $\kappa(P)$ formally smooth over $K$. If $g\in P$ and all partial derivatives of $g$ lie in $P$, then $g\in\mathfrak m^2$ in $K[x]_P$; and elements of $P$ whose classes in the cotangent space are linearly independent have linearly independent jacobian rows over $\kappa(P)$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Jacobian.algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_95.hex_9c.Thm_WeilConjectures_ArtinApprox_Jacobian_algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem
import Mathlib
import Definitions.hex_10.hex_f9.Def_WeilConjectures_ArtinApprox_Jacobian

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The jacobian criterion at a prime with formally smooth residue field -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Jacobian

open IsLocalRing MvPolynomial

universe u v

section Main

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem algebraMap_mem_maximalIdeal_sq_of_mem_of_forall_pderiv_mem
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    [Algebra.FormallySmooth K (ResidueField (Localization.AtPrime I))] {g : MvPolynomial σ K}
    (hg : g ∈ I) (hd : ∀ v, pderiv v g ∈ I) :
    algebraMap _ (Localization.AtPrime I) g ∈ maximalIdeal (Localization.AtPrime I) ^ 2 := by
  exact algebraMap_mem_maximalIdeal_sq_of_forall_pderiv_mem
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ I g).mpr hg)
    (fun v ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff _ I _).mpr (hd v))

theorem linearIndependent_residue_pderiv (I : Ideal (MvPolynomial σ K))
    [I.IsPrime] [Algebra.FormallySmooth K (ResidueField (Localization.AtPrime I))]
    {ι : Type*} [Fintype ι] (g : ι → I)
    (hli : LinearIndependent (ResidueField (Localization.AtPrime I))
      (fun i ↦ cotangentOfMem I (g i))) :
    LinearIndependent (ResidueField (Localization.AtPrime I))
      (fun i v ↦ residue (Localization.AtPrime I)
        (algebraMap _ (Localization.AtPrime I) (pderiv v (g i : MvPolynomial σ K)))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose α hα using fun j ↦ residue_surjective (c j)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite I.primeCompl α
  choose a' ha' using hb
  have hbunit : residue (Localization.AtPrime I)
      (algebraMap _ (Localization.AtPrime I) (b : MvPolynomial σ K)) ≠ 0 := by
    rw [Ne, residue_algebraMap_eq_zero_iff]; exact b.2
  have hca : ∀ j, residue (Localization.AtPrime I) (algebraMap _ (Localization.AtPrime I) (a' j)) =
      residue (Localization.AtPrime I)
        (algebraMap _ (Localization.AtPrime I) (b : MvPolynomial σ K)) * c j := by
    intro j; rw [ha' j, Algebra.smul_def, map_mul, hα]
  have hsumI : ∀ v, ∑ j, a' j * pderiv v (g j : MvPolynomial σ K) ∈ I := by
    intro v
    rw [← residue_algebraMap_eq_zero_iff]
    have := congrFun hc v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [map_sum, map_sum]
    simp only [map_mul]
    rw [← mul_zero (residue (Localization.AtPrime I)
      (algebraMap _ (Localization.AtPrime I) (b : MvPolynomial σ K))), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hca j]
    ring
  set G := ∑ j, a' j * (g j : MvPolynomial σ K) with hG
  have hGI : G ∈ I := Ideal.sum_mem _ fun j _ ↦ I.mul_mem_left _ (g j).2
  have hGd : ∀ v, pderiv v G ∈ I := by
    intro v
    have : pderiv v G = ∑ j, a' j * pderiv v (g j : MvPolynomial σ K) +
        ∑ j, (g j : MvPolynomial σ K) * pderiv v (a' j) := by
      simp only [G, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [this]
    exact I.add_mem (hsumI v) (Ideal.sum_mem _ fun j _ ↦ I.mul_mem_right _ (g j).2)
  have hsq := algebraMap_mem_maximalIdeal_sq_of_mem_of_forall_pderiv_mem I hGI hGd
  have hcot := sum_smul_cotangentOfMem_eq_zero I a' g hsq
  have h0 := (Fintype.linearIndependent_iff.mp hli) _ hcot i
  rw [hca, mul_eq_zero] at h0
  exact h0.resolve_left hbunit

end Main

end WeilConjectures.ArtinApprox.Jacobian


