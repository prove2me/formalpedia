-- Prove2me | Definitions.hex_36.hex_b0.Def_P06_FiniteSelectedSlotsModel
-- name    : P06_FiniteSelectedSlotsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:45:53.182593+00:00
-- url     : https://prove2.me/theorems/36b03f7b-1926-5593-9f79-5aabf2849814
-- title:
--   Finite selected polynomial variables and residual reindexing
-- statement:
--   For an arbitrary variable type and a finite selected subset S, reindex the variables into selected and complementary coordinates, and transport the Boolean relation ideal back to the original polynomial ring.
-- source:
--   P06 research archive, repair using a fixed collection of Boolean slots; arbitrary finite-subset algebraic criterion; no originality claim.

import Definitions.hex_d5.hex_45.Def_P06_FiniteBooleanSlotModel

open MvPolynomial

variable {σ : Type*} [DecidableEq σ]

/-- The selected coordinates and their complement form a sum decomposition of `σ`. -/
noncomputable def selectedSumEquiv (S : Finset σ) :
    Fin (Fintype.card {i : σ // i ∈ S}) ⊕ {i : σ // i ∉ S} ≃ σ := by
  classical
  exact
    (Equiv.sumCongr (Fintype.equivFin {i : σ // i ∈ S}).symm (Equiv.refl _)).trans
      (Equiv.sumCompl (fun i : σ => i ∈ S))

/-- Reindex a multivariate polynomial so the selected finite coordinates come first and
all unselected coordinates are coefficients. -/
@[irreducible] noncomputable def selectedVariableReindex (R : Type*) [CommRing R] (S : Finset σ) :
    MvPolynomial σ R ≃ₐ[R]
      MvPolynomial (Fin (Fintype.card {i : σ // i ∈ S}))
        (MvPolynomial {i : σ // i ∉ S} R) := by
  let e := selectedSumEquiv S
  exact (MvPolynomial.renameEquiv R e.symm).trans
    (MvPolynomial.sumAlgEquiv R (Fin (Fintype.card {i : σ // i ∈ S}))
      {i : σ // i ∉ S})

/-- The ideal of Boolean relations on the chosen finite coordinate set, transported back
from its selected-coordinate presentation. -/
noncomputable def selectedBooleanIdeal (R : Type*) [CommRing R] (S : Finset σ) :
    Ideal (MvPolynomial σ R) :=
  Ideal.map (selectedVariableReindex R S).symm.toRingHom
    (finiteBooleanRelationIdeal (Fintype.card {i : σ // i ∈ S}))


