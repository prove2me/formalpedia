-- Prove2me | Definitions.hex_e4.hex_99.Def_P06_GlobalBagIPSCoeffs
-- name    : P06_GlobalBagIPSCoeffs
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T01:55:26.515731+00:00
-- url     : https://prove2.me/theorems/e499f77a-c45e-5016-82cc-be28525ab62f
-- title:
--   Finite source coefficients for the global-bag Boolean IPS identity
-- statement:
--   Extracts explicit coefficient functions for clause-failure polynomials and Boolean axioms from the published ideal-membership ordinary IPS identity.
-- source:
--   Standalone coefficient extraction over the public P06_GlobalBagIPS ideal-membership theorem using Mathlib's Ideal.mem_span_range_iff_exists_fun and Fintype.sum_sum_type.

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_09.hex_61.Def_P06_GlobalBagIPS

open scoped BigOperators

namespace P06GlobalBagIPSCoeffs

abbrev Poly (n : ℕ) := P06GlobalBagIPS.Poly n

noncomputable def boolGen {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i : Poly n) ^ 2 + MvPolynomial.X i

noncomputable def sourceGen {n : ℕ} {C : Type*}
    (occ : C → List (Fin n × Bool)) : C ⊕ Fin n → Poly n :=
  Sum.elim (P06GlobalBagIPS.clauseFailure occ) boolGen

theorem sourceGen_range {n : ℕ} {C : Type*}
    (occ : C → List (Fin n × Bool)) :
    Set.range (sourceGen occ) =
      Set.range (P06GlobalBagIPS.clauseFailure occ) ∪ Set.range boolGen := by
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    cases j with
    | inl c => exact Or.inl ⟨c, rfl⟩
    | inr i => exact Or.inr ⟨i, rfl⟩
  · intro hp
    rcases hp with hp | hp
    · rcases hp with ⟨c, rfl⟩
      exact ⟨Sum.inl c, rfl⟩
    · rcases hp with ⟨i, rfl⟩
      exact ⟨Sum.inr i, rfl⟩

theorem explicit_ordinary_ips_coefficients
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ)
    (hunsat : P06GlobalBagIPS.Unsat occ clauses) :
    ∃ (src : C → Poly n) (boolC : Fin n → Poly n),
      1 = (∑ c : C, src c * P06GlobalBagIPS.clauseFailure occ c) +
        ∑ i : Fin n, boolC i * boolGen i := by
  classical
  let g := sourceGen (n := n) occ
  have hmem : (1 : Poly n) ∈ Ideal.span (Set.range g) := by
    rw [show Set.range g =
      Set.range (P06GlobalBagIPS.clauseFailure occ) ∪ Set.range boolGen by
        exact sourceGen_range occ]
    exact P06GlobalBagIPS.one_mem_span_CNF_and_boolean
      occ clauses hnd hcomplete hunsat
  obtain ⟨coeff, hcoeff⟩ :=
    (Ideal.mem_span_range_iff_exists_fun
      (x := (1 : Poly n)) (v := g)).mp hmem
  refine ⟨fun c => coeff (Sum.inl c), fun i => coeff (Sum.inr i), ?_⟩
  calc
    1 = ∑ j : C ⊕ Fin n, coeff j * g j := hcoeff.symm
    _ = (∑ c : C, coeff (Sum.inl c) *
          P06GlobalBagIPS.clauseFailure occ c) +
        ∑ i : Fin n, coeff (Sum.inr i) * boolGen i := by
      rw [Fintype.sum_sum_type]
      simp [g, sourceGen, boolGen]

end P06GlobalBagIPSCoeffs


