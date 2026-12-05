-- Prove2me | Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem
-- name    : WeilConjectures_Etale_HenselianFiniteIdem
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:37.530728+00:00
-- url     : https://prove2.me/theorems/6157f1a7-54f6-545b-94e7-7c4d2601d614
-- title:
--   Finite algebras over a henselian local ring: maximal ideals, idempotents, and sections of étale algebras
-- statement:
--   - An idempotent in the Jacobson radical is zero; a nonzero idempotent avoids some maximal ideal.
--   - For an integral extension $C$ of a local ring $A$, every maximal ideal of $C$ lies over $\mathfrak m_A$, and $\mathfrak m_AC$ is in the Jacobson radical.
--   - For $A$ henselian local and $R'$ étale over $A$ with a prime $P$ over $\mathfrak m_A$ with residue field $\kappa(\mathfrak m_A)$, there is an $A$-algebra section $R'\to A$ with kernel $P$.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_01.Def_WeilConjectures_Etale_HenselianPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite algebras over a henselian local ring: maximal ideals, idempotents, and sections of étale algebras -/

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

lemma eq_zero_of_isIdempotentElem_of_mem_jacobson {C : Type*} [CommRing C] {x : C}
    (hx : IsIdempotentElem x) (hj : x ∈ Ideal.jacobson ⊥) : x = 0 :=
  eq_of_isIdempotentElem_of_mk_eq (I := Ideal.jacobson ⊥) le_rfl hx IsIdempotentElem.zero
    (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hj)

lemma comap_eq_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] {C : Type*} [CommRing C]
    [Algebra A C] [Algebra.IsIntegral A C] (M : Ideal C) [M.IsMaximal] :
    M.comap (algebraMap A C) = maximalIdeal A :=
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) M
  IsLocalRing.eq_maximalIdeal this

lemma map_maximalIdeal_le_jacobson {A : Type*} [CommRing A] [IsLocalRing A] {C : Type*}
    [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] :
    (maximalIdeal A).map (algebraMap A C) ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  have : m ∈ M.comap (algebraMap A C) := by rw [comap_eq_maximalIdeal M]; exact hm
  exact this

lemma exists_section_comap_eq {A : Type u} [CommRing A] [HenselianLocalRing A]
    {R' : Type u} [CommRing R'] [Algebra A R'] [Algebra.Etale A R'] (P : Ideal R') [P.IsPrime]
    [P.LiesOver (maximalIdeal A)]
    (hbij : Function.Bijective (Ideal.ResidueField.mapₐ (maximalIdeal A) P (Algebra.ofId A R')
      (P.over_def (maximalIdeal A)))) :
    ∃ τ : R' →ₐ[A] A, (maximalIdeal A).comap τ.toRingHom = P := by
  let E₁ : (A ⧸ maximalIdeal A) ≃ₐ[A] (maximalIdeal A).ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom A _ _)
      (maximalIdeal A).bijective_algebraMap_quotient_residueField
  let E₂ := AlgEquiv.ofBijective _ hbij
  let σ : R' →ₐ[A] A ⧸ maximalIdeal A :=
    (E₁.symm.toAlgHom.comp E₂.symm.toAlgHom).comp (IsScalarTower.toAlgHom A R' P.ResidueField)
  have : IsLocalRing (A ⧸ maximalIdeal A) :=
    inferInstanceAs (IsLocalRing (IsLocalRing.ResidueField A))
  obtain ⟨τ, hτ⟩ := exists_lift_of_isLocalRing σ
  refine ⟨τ, Ideal.ext fun r ↦ ?_⟩
  have h1 : Ideal.Quotient.mk _ (τ r) = σ r := congrArg (fun φ : R' →ₐ[A] _ ↦ φ r) hτ
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mk _ (τ r) = 0 ↔ r ∈ P
  rw [h1, ← Ideal.ker_algebraMap_residueField P, RingHom.mem_ker]
  change E₁.symm (E₂.symm (algebraMap R' P.ResidueField r)) = 0 ↔ _
  exact (map_eq_zero_iff _ E₁.symm.injective).trans (map_eq_zero_iff _ E₂.symm.injective)

lemma exists_isMaximal_notMem_of_isIdempotentElem {D : Type*} [CommRing D] {z : D}
    (hz : IsIdempotentElem z) (hz0 : z ≠ 0) : ∃ M : Ideal D, M.IsMaximal ∧ z ∉ M := by
  have hu : ¬ IsUnit (1 - z) := fun hu ↦ hz0 (by
    have : (1 - z) * z = 0 := by rw [sub_mul, one_mul, hz.eq, sub_self]
    exact (hu.mul_right_eq_zero).mp this)
  obtain ⟨M, hM, hzM⟩ := exists_max_ideal_of_mem_nonunits hu
  refine ⟨M, hM, fun h ↦ hM.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩
  have := M.add_mem hzM h
  rwa [sub_add_cancel] at this

end WeilConjectures.Etale.HenselPair


