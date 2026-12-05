-- Prove2me | Definitions.hex_38.hex_5d.Def_WeilConjectures_HigherDirectImage_CurveSepPoint
-- name    : WeilConjectures_HigherDirectImage_CurveSepPoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:29.377167+00:00
-- url     : https://prove2.me/theorems/385dad06-57ae-5ccc-aa56-00e1f45e5caf
-- title:
--   A nonzero smooth algebra over a separably closed field has a rational point
-- statement:
--   Let $\kappa$ be a separably closed field. Then $\kappa$ is infinite (otherwise an Artin–Schreier polynomial would have no root), a nonzero polynomial over $\kappa$ does not vanish at some point of $\kappa^n$, an étale algebra over $\kappa[X_1,\dots,X_n]$ that is nonzero has a $\kappa$-point, and every nonzero smooth $\kappa$-algebra has a $\kappa$-algebra map to $\kappa$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A nonzero smooth algebra over a separably closed field has a rational point -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures.HigherDirectImage.Curve

variable {κ : Type} [Field κ] [IsSepClosed κ]

theorem infinite_of_isSepClosed : Infinite κ := by
  refine Infinite.of_not_fintype fun hfin => ?_
  obtain ⟨p, hp⟩ := CharP.exists κ
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C (k := κ)
    (n := Fintype.card κ) 1 (-1) (-1) (FiniteField.cast_card_eq_zero κ)
    Fintype.one_lt_card (by simp)
  rw [FiniteField.pow_card] at hx
  simp at hx

theorem exists_eval_ne_zero {n : ℕ} {h : MvPolynomial (Fin n) κ} (hh : h ≠ 0) :
    ∃ a : Fin n → κ, MvPolynomial.eval a h ≠ 0 := by
  have := infinite_of_isSepClosed (κ := κ)
  by_contra H
  push Not at H
  exact hh (MvPolynomial.funext fun a => by simpa using H a)

theorem exists_algHom_of_etale_mvPolynomial {T : Type} [CommRing T] [Algebra κ T] [Nontrivial T]
    {n : ℕ} [Algebra (MvPolynomial (Fin n) κ) T] [IsScalarTower κ (MvPolynomial (Fin n) κ) T]
    [Algebra.Etale (MvPolynomial (Fin n) κ) T] : Nonempty (T →ₐ[κ] κ) := by
  set P := MvPolynomial (Fin n) κ
  have hopen := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := P) (S := T) _ isOpen_univ
  obtain ⟨Q⟩ : Nonempty (PrimeSpectrum T) := inferInstance
  obtain ⟨_, ⟨h, rfl⟩, hxh, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_image_of_mem _ (Set.mem_univ Q)) hopen
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hxh
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hh
  set m : Ideal P := RingHom.ker (MvPolynomial.eval a)
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)
  obtain ⟨q, -, hq⟩ := hsub (show (⟨m, hm.isPrime⟩ : PrimeSpectrum P) ∈ (PrimeSpectrum.basicOpen h : Set _) from ha)
  have : q.asIdeal.LiesOver m := ⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver m q.asIdeal
  have : Algebra.IsSeparable m.ResidueField q.asIdeal.ResidueField := inferInstance
  have hsm : Function.Surjective (algebraMap κ m.ResidueField) := by
    intro y
    obtain ⟨x, rfl⟩ := m.algebraMap_residueField_surjective y
    refine ⟨MvPolynomial.eval a x, ?_⟩
    rw [IsScalarTower.algebraMap_apply κ P m.ResidueField, eq_comm, ← sub_eq_zero, ← map_sub,
      Ideal.algebraMap_residueField_eq_zero]
    rw [RingHom.mem_ker, map_sub, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, sub_self]
  have : Algebra.IsSeparable κ m.ResidueField := ⟨fun y => by
    obtain ⟨c, rfl⟩ := hsm y
    exact isSeparable_algebraMap c⟩
  have : Algebra.IsSeparable κ q.asIdeal.ResidueField := Algebra.IsSeparable.trans κ m.ResidueField _
  have hb : Function.Bijective (algebraMap κ q.asIdeal.ResidueField) :=
    ⟨(algebraMap κ _).injective, IsSepClosed.algebraMap_surjective κ _⟩
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId κ _) hb).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom κ T q.asIdeal.ResidueField)⟩

theorem exists_algHom_of_smooth (S : Type) [CommRing S] [Algebra κ S] [Nontrivial S]
    [Algebra.Smooth κ S] : Nonempty (S →ₐ[κ] κ) := by
  obtain ⟨p, hp⟩ := Ideal.exists_maximal S
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := κ) (p := p)
  have : Nontrivial (Localization.Away f) := by
    have hu : IsUnit (algebraMap S (Localization.AtPrime p) f) :=
      IsLocalization.map_units (Localization.AtPrime p) (⟨f, hf⟩ : p.primeCompl)
    exact (IsLocalization.Away.lift f hu).domain_nontrivial
  obtain ⟨φ⟩ := exists_algHom_of_etale_mvPolynomial (κ := κ) (T := Localization.Away f) (n := n)
  exact ⟨φ.comp (IsScalarTower.toAlgHom κ S _)⟩

end WeilConjectures.HigherDirectImage.Curve


