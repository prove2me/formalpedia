-- Prove2me | Definitions.hex_31.hex_be.Def_WeilConjectures_TraceFormula_ProjMuLift
-- name    : WeilConjectures_TraceFormula_ProjMuLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:38:10.434357+00:00
-- url     : https://prove2.me/theorems/31beb059-34b7-53d0-81dd-548c274814dd
-- title:
--   Factoring polynomials over an algebraically closed field
-- statement:
--   A nonzero polynomial of degree at most $n+1$ over an algebraically closed field factors as $FG$ with $\deg F\le n$, $\deg G\le1$; a point of projective space over a field lies in some standard chart.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_57.Def_WeilConjectures_TraceFormula_ProjMuFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Factoring polynomials over an algebraically closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

lemma vecPoly_coeff {A : Type*} [CommRing A] {n : ℕ} (P : A[X]) (hP : P.natDegree ≤ n) :
    vecPoly (fun a : Fin (n + 1) ↦ P.coeff a) = P := by
  ext m
  rw [coeff_vecPoly]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma exists_coeff_ne_zero {K : Type*} [Field K] {n : ℕ} {F : K[X]} (hF : F ≠ 0)
    (hd : F.natDegree ≤ n) : ∃ a : Fin (n + 1), F.coeff a ≠ 0 :=
  ⟨⟨F.natDegree, by omega⟩, leadingCoeff_ne_zero.2 hF⟩

lemma exists_factor {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (P : K[X]) (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ n + 1) : ∃ F G : K[X], P = F * G ∧ F ≠ 0 ∧ G ≠ 0 ∧
      F.natDegree ≤ n ∧ G.natDegree ≤ 1 := by
  by_cases h0 : P.natDegree = 0
  · exact ⟨P, 1, (mul_one P).symm, hP, one_ne_zero, by omega, by simp⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP]
      exact_mod_cast h0)
    have e := (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hr
    refine ⟨P /ₘ (X - C r), X - C r, by rw [mul_comm, e], ?_, X_sub_C_ne_zero r, ?_,
      by rw [natDegree_X_sub_C]⟩
    · intro h
      rw [h, mul_zero] at e
      exact hP e.symm
    · rw [Polynomial.natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
      omega

variable {R : Type} [CommRing R] {N : ℕ} {Ω : Type} [Field Ω]

/-- The identification of `Ω` with the global sections of `Spec Ω`. -/
abbrev ψΩ : Ω →+* Γ(Spec (.of Ω), ⊤) := (Scheme.ΓSpecIso (.of Ω)).inv.hom

lemma isUnit_ψ {r : Ω} (hr : r ≠ 0) : IsUnit (ψΩ r) := (IsUnit.mk0 r hr).map _

lemma basicOpen_ψ_eq_top {r : Ω} (hr : r ≠ 0) : (Spec (.of Ω)).basicOpen (ψΩ r) = ⊤ :=
  Scheme.basicOpen_of_isUnit _ (isUnit_ψ hr)

lemma iSup_basicOpen_ψ {n : ℕ} {F : Polynomial Ω} (hF : F ≠ 0) (hd : F.natDegree ≤ n) :
    ⨆ a : Fin (n + 1), (Spec (.of Ω)).basicOpen (ψΩ (F.coeff a)) = ⊤ := by
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hF hd
  exact eq_top_iff.2 ((basicOpen_ψ_eq_top ha).ge.trans
    (le_iSup (fun a : Fin (n + 1) ↦ (Spec (.of Ω)).basicOpen (ψΩ (F.coeff a))) a))

lemma exists_top_le {M : ℕ} (a : Spec (.of Ω) ⟶ PS R M) : ∃ k, ⊤ ≤ a ⁻¹ᵁ DX R M k := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  have hx : a x ∈ ⨆ k, DX R M k := by rw [iSup_DX]; trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  refine ⟨k, fun y _ ↦ ?_⟩
  have : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  rwa [Subsingleton.elim y x]

end WeilConjectures.TraceFormula.Proj


