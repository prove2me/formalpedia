-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.lemma_5_24
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T15:00:26.566639+00:00
-- url     : https://prove2.me/submissions/e414f54c-d1e4-467a-b63a-8219bd2282a0

import Definitions.hex_45.hex_d7.Def_DetSupportRank_DeterminantSupport_Specialization

noncomputable section
open scoped BigOperators
namespace DetSupportRank.DeterminantSupport
attribute [local instance] Classical.propDecidable Classical.decEq

theorem l524_gen {K : Type*} [Field K] {m d : ℕ}
    (p : Fin m → Fin d → ℤ) (M : GradedModuleData K (Fin m) (Fin d))
    (hg : IsGraded p M) (c : Fin m → K) (hc : AgreesWithGrading p c)
    (f : MvPolynomial (Fin m) K) (x : M.Carrier) :
    f • x - (MvPolynomial.eval c f) • x ∈
      ⨆ u, (M.piece u ⊓ evaluationRelations M c) := by
  obtain ⟨s, xs, hxs, rfl⟩ := hg.1.1 x
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun v hv => ?_
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    have hR : (MvPolynomial.monomial e a) • xs v
        - (MvPolynomial.eval c (MvPolynomial.monomial e a)) • xs v ∈ evaluationRelations M c :=
      Submodule.subset_span ⟨_, _, rfl⟩
    have hP : (MvPolynomial.monomial e a) • xs v
        - (MvPolynomial.eval c (MvPolynomial.monomial e a)) • xs v
          ∈ M.piece (monomialDegree p e + v) := by
      have hh : Homogeneous p (monomialDegree p e) (MvPolynomial.monomial e a) := by
        intro e' he'
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')]
      have h1 := hg.2 _ _ _ hh _ (hxs v hv)
      by_cases hw : monomialDegree p e = 0
      · refine Submodule.sub_mem _ h1 ?_
        rw [hw, zero_add]; exact Submodule.smul_mem _ _ (hxs v hv)
      · rw [hc _ hw _ hh, zero_smul, sub_zero]; exact h1
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_inf.mpr ⟨hP, hR⟩)
  | add f g hf hg' =>
    have : (f + g) • xs v - (MvPolynomial.eval c (f + g)) • xs v =
      (f • xs v - (MvPolynomial.eval c f) • xs v)
        + (g • xs v - (MvPolynomial.eval c g) • xs v) := by
      rw [add_smul, map_add, add_smul]; abel
    rw [this]; exact Submodule.add_mem _ hf hg'

theorem l524_R_le {K : Type*} [Field K] {m d : ℕ}
    (p : Fin m → Fin d → ℤ) (M : GradedModuleData K (Fin m) (Fin d))
    (hg : IsGraded p M) (c : Fin m → K) (hc : AgreesWithGrading p c) :
    evaluationRelations M c ≤ ⨆ u, (M.piece u ⊓ evaluationRelations M c) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, x, rfl⟩
  exact l524_gen p M hg c hc f x

theorem lemma_5_24 {K : Type*} [Field K] {m d : ℕ}
    (p : Fin m → Fin d → ℤ) (M : GradedModuleData K (Fin m) (Fin d))
    (hg : IsGraded p M) (c : Fin m → K) (hc : AgreesWithGrading p c) :
    IsDirectGrading (specializedPiece M c) ∧
    (∀ u, specializedPiece M c u = Submodule.span K
      {x | ∃ y ∈ M.piece u, specializationMap M c y = x}) ∧
    (∀ (N : GradedModuleData K (Fin m) (Fin d)), IsGraded p N →
      ∀ φ : M.Carrier →ₗ[MvPolynomial (Fin m) K] N.Carrier,
      PreservesDegrees M N φ → ∀ u, ∀ x ∈ specializedPiece M c u,
      specializeLinearMap M N c φ x ∈ specializedPiece N c u) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨s, ys, hys, rfl⟩ := hg.1.1 y
    refine ⟨s, fun u => specializationMap M c (ys u),
      fun u hu => Submodule.mem_map_of_mem (hys u hu), ?_⟩
    rw [← map_sum]; rfl
  · intro s v hv hsum
    have hy : ∀ u, ∃ y, y ∈ M.piece u ∧
        (v u ∈ specializedPiece M c u → specializationMap M c y = v u) := by
      intro u
      by_cases h : v u ∈ specializedPiece M c u
      · obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.mp h
        exact ⟨y, hy, fun _ => hyv⟩
      · exact ⟨0, Submodule.zero_mem _, fun h' => absurd h' h⟩
    choose y hyM hyv using hy
    have hv' : ∀ u ∈ s, specializationMap M c (y u) = v u := fun u hu => hyv u (hv u hu)
    have hsR : ∑ u ∈ s, y u ∈ evaluationRelations M c := by
      have : specializationMap M c (∑ u ∈ s, y u) = 0 := by
        rw [map_sum, Finset.sum_congr rfl hv', hsum]
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    obtain ⟨r, hr, hrs⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (l524_R_le p M hg c hc hsR)
    have h2 : ∑ u ∈ s ∪ r.support, r u = ∑ u ∈ s, y u := by
      rw [← hrs]
      exact (Finsupp.sum_of_support_subset r Finset.subset_union_right
        (fun _ m => m) (fun _ _ => rfl)).symm
    have hzero : ∑ u ∈ s ∪ r.support, ((if u ∈ s then y u else 0) - r u) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr Finset.subset_union_left, h2, sub_self]
    have hmem : ∀ u ∈ s ∪ r.support,
        ((if u ∈ s then y u else 0) - r u) ∈ M.piece u := fun u _ => by
      refine Submodule.sub_mem _ ?_ (Submodule.mem_inf.mp (hr u)).1
      split_ifs
      · exact hyM u
      · exact Submodule.zero_mem _
    intro u hu
    have h0 := hg.1.2 _ _ hmem hzero u (Finset.mem_union_left _ hu)
    rw [if_pos hu, sub_eq_zero] at h0
    rw [← hv' u hu, h0]
    simpa [specializationMap, Submodule.Quotient.mk_eq_zero] using (Submodule.mem_inf.mp (hr u)).2
  · intro u
    rw [specializedPiece, ← Submodule.span_eq ((M.piece u).map (specializationMap M c))]
    congr 1
  · intro N _ φ hφ u x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨φ y, hφ u y hy, rfl⟩

end DetSupportRank.DeterminantSupport

open DetSupportRank.DeterminantSupport

theorem solution {K : Type*} [Field K] {m d : ℕ}
    (p : Fin m → Fin d → ℤ) (M : GradedModuleData K (Fin m) (Fin d))
    (hg : IsGraded p M) (c : Fin m → K) (hc : AgreesWithGrading p c) :
    IsDirectGrading (specializedPiece M c) ∧
    (∀ u, specializedPiece M c u = Submodule.span K
      {x | ∃ y ∈ M.piece u, specializationMap M c y = x}) ∧
    (∀ (N : GradedModuleData K (Fin m) (Fin d)), IsGraded p N →
      ∀ φ : M.Carrier →ₗ[MvPolynomial (Fin m) K] N.Carrier,
      PreservesDegrees M N φ → ∀ u, ∀ x ∈ specializedPiece M c u,
      specializeLinearMap M N c φ x ∈ specializedPiece N c u) :=
  lemma_5_24 p M hg c hc
