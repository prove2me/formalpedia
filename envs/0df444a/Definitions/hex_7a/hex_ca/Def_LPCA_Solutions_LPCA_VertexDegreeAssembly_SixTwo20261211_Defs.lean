-- Prove2me | Definitions.hex_7a.hex_ca.Def_LPCA_Solutions_LPCA_VertexDegreeAssembly_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_VertexDegreeAssembly_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:57:19.79137+00:00
-- url     : https://prove2.me/theorems/7aca85be-8954-5d78-92cd-1b8714b7738c
-- title:
--   Vertex Degree Assembly — Theorem 2.5 development
-- statement:
--   Selected constructions and results for vertex degree assembly, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Generic assembly of an integer-graded family vanishing at negative
--   distinguished exponents. Keeping the family abstract makes all degree casts
--   independent of the construction of its component modules.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_VertexDegreeAssembly.lean, selected declarations in lines 18–77; source SHA-256 5b8748123af6fe3403489eb8db402bb90301763f3a6060f8c063c1cc4fbfb236; exact-source certificate Sapelo2 job 50985839.

import Mathlib
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Definitions.hex_3d.hex_dd.Def_LPCA
import Definitions.hex_14.hex_fb.Def_LPCA_Proofs_BassLyubeznik_SignedCore_Common_Defs
import Definitions.hex_8c.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_dd_sum_Defs
import Definitions.hex_40.hex_e0.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_insert_Defs
import Definitions.hex_cb.hex_d3.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_mul_self_Defs
import Definitions.hex_bd.hex_d2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_exists_insert_of_inc_ne_zero_Defs
import Definitions.hex_97.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_hc_inc_sum_Defs
import Definitions.hex_60.hex_23.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_eq_zero_Defs
import Definitions.hex_90.hex_fe.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_inc_sum_Defs
import Definitions.hex_86.hex_e4.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_insert_Defs
import Definitions.hex_a5.hex_50.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_sdiff_Defs
import Definitions.hex_62.hex_49.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_erase_self_Defs
import Definitions.hex_3e.hex_4c.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_gt_Defs
import Definitions.hex_3c.hex_a2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_lt_Defs
import Definitions.hex_68.hex_73.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_sdiff_add_Defs
import Definitions.hex_19.hex_9f.Def_LPCA_Solutions_LPCA_CechComplex_Defs
import Definitions.hex_0e.hex_17.Def_LPCA_Solutions_LPCA_CechComplex_MinusOne20261025_Defs
import Definitions.hex_a0.hex_ae.Def_LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_ce.hex_0c.Def_LPCA_Solutions_LPCA_CechDifferential_MinusOne20261025_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_5e.hex_9b.Def_LPCA_Solutions_LPCA_CechSquareZero_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_0a.hex_cd.Def_LPCA_Solutions_LPCA_CechTerms_MinusOne20261025_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_bd.hex_fd.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixOne20261024_Defs
import Definitions.hex_e2.hex_9f.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixTwo20261211_Defs
import Definitions.hex_71.hex_56.Def_LPCA_Solutions_LPCA_CechVariableNaturality_Defs
import Definitions.hex_bc.hex_ae.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixOne20261024_Defs
import Definitions.hex_0f.hex_74.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixTwo20261211_Defs
import Definitions.hex_bb.hex_73.Def_LPCA_Solutions_LPCA_ComplementCech_Defs
import Definitions.hex_b1.hex_1b.Def_LPCA_Solutions_LPCA_ComplementCech_SixOne20261024_Defs
import Definitions.hex_e9.hex_da.Def_LPCA_Solutions_LPCA_ComplementLocalizations_SixOne20261024_Defs
import Definitions.hex_96.hex_c2.Def_LPCA_Solutions_LPCA_ComplementNaturality_SixOne20261024_Defs
import Definitions.hex_6c.hex_7c.Def_LPCA_Solutions_LPCA_ComplementRings_Defs
import Definitions.hex_db.hex_29.Def_LPCA_Solutions_LPCA_ComplementRings_SixOne20261024_Defs
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (R : Type u) [Ring R]

/-- Generic assembly of an integer-graded family vanishing at negative
distinguished exponents. Keeping the family abstract makes all degree casts
independent of the construction of its component modules. -/
noncomputable def vertexDegreeAssemblyEquiv (i : V)
    (A : (V → ℤ) → ModuleCat.{u} R)
    (hzero : ∀ a, ¬ (0 ≤ a i) → Subsingleton (A a))
    (B : Option ℕ → ModuleCat.{u} R)
    (E : ∀ o, DirectSum ({v : V // v ≠ i} → ℤ)
      (fun b => A (extendVertexDegree i (vertexExponent o) b)) ≃ₗ[R] B o) :
    DirectSum (V → ℤ) (fun a => A a) ≃ₗ[R] DirectSum (Option ℕ) (fun o => B o) := by
  classical
  let e0 := directSumRestrictionEquiv R (fun a => A a) (fun a => 0 ≤ a i) hzero
  let e1 := DirectSum.lequivCongrLeft R (M := fun a : {a : V → ℤ // 0 ≤ a i} => A a.1)
    (vertexDegreeSigmaEquiv i)
  let e2 := DirectSum.sigmaLcurryEquiv (R := R)
    (δ := fun (o : Option ℕ) (b : {v : V // v ≠ i} → ℤ) =>
      A (((vertexDegreeSigmaEquiv i).symm ⟨o, b⟩).1))
  let ec := DirectSum.congrLinearEquiv (fun o : Option ℕ =>
    DirectSum.congrLinearEquiv (fun b : {v : V // v ≠ i} → ℤ =>
      (eqToIso (congrArg A (vertexDegreeSigmaEquiv_symm i o b))).toLinearEquiv))
  exact e0.trans (e1.trans (e2.trans (ec.trans (DirectSum.congrLinearEquiv E))))

theorem vertexDegreeAssemblyEquiv_lof (i : V)
    (A : (V → ℤ) → ModuleCat.{u} R)
    (hzero : ∀ a, ¬ (0 ≤ a i) → Subsingleton (A a))
    (B : Option ℕ → ModuleCat.{u} R)
    (E : ∀ o, DirectSum ({v : V // v ≠ i} → ℤ)
      (fun b => A (extendVertexDegree i (vertexExponent o) b)) ≃ₗ[R] B o)
    (o : Option ℕ) (b : {v : V // v ≠ i} → ℤ)
    (x : A (extendVertexDegree i (vertexExponent o) b)) :
    vertexDegreeAssemblyEquiv R i A hzero B E
        (DirectSum.lof R (V → ℤ) (fun a => A a)
          (extendVertexDegree i (vertexExponent o) b) x) =
      DirectSum.lof R (Option ℕ) (fun o => B o) o
        (E o (DirectSum.lof R ({v : V // v ≠ i} → ℤ)
          (fun b => A (extendVertexDegree i (vertexExponent o) b)) b x)) := by
  classical
  have hi : 0 ≤ extendVertexDegree i (vertexExponent o) b i := by
    cases o <;> simp only [extendVertexDegree_self, vertexExponent] <;> omega
  simp only [vertexDegreeAssemblyEquiv, LinearEquiv.trans_apply,
    directSumRestrictionEquiv_lof, hi]
  cases o with
  | none =>
    erw [DirectSum.lequivCongrLeft_lof R
      (M := fun t : {a : V → ℤ // 0 ≤ a i} => A t.1)
      (e := vertexDegreeSigmaEquiv i)
      (i := ⟨extendVertexDegree i (vertexExponent none) b, hi⟩)
      (k := (⟨none, b⟩ : Σ _ : Option ℕ, ({v : V // v ≠ i} → ℤ))) rfl x x rfl]
    simp only [directSumSigmaCurryEquiv_lof, directSumCongrEquiv_lof,
      Iso.toLinearEquiv_apply, eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply]
    rfl
  | some n =>
    erw [DirectSum.lequivCongrLeft_lof R
      (M := fun t : {a : V → ℤ // 0 ≤ a i} => A t.1)
      (e := vertexDegreeSigmaEquiv i)
      (i := ⟨extendVertexDegree i (vertexExponent (some n)) b, hi⟩)
      (k := (⟨some n, b⟩ : Σ _ : Option ℕ, ({v : V // v ≠ i} → ℤ))) rfl x x rfl]
    simp only [directSumSigmaCurryEquiv_lof, directSumCongrEquiv_lof,
      Iso.toLinearEquiv_apply, eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply]
    rfl

end LPCA


