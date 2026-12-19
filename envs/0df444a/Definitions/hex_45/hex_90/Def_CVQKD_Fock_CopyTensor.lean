-- Prove2me | Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
-- name    : CVQKD_Fock_CopyTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:47.07823+00:00
-- url     : https://prove2.me/theorems/4590c2f5-7482-5d5a-9635-b35288912948
-- title:
--   CVQKD definitions for Fock / CopyTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.CopyTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coupling_copyMatrix_split`, `modeRename`, `modeRename_ket`, `modeRename_polynomial`, `occupationWeight_equivMapDomain`, `pairPolynomial_split`, `splitModes`, `splitModes_left_first`, `splitModes_left_second`, `splitModes_right_first`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.CopyTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/CopyTensor.lean#L14-L92

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators ComplexConjugate TensorProduct
open MvPolynomial Matrix

namespace CVQKD.Fock

variable {M N : Type*}

/-- Forward relabelling of physical modes, implemented as an occupation-coordinate isometry. -/
def modeRename (e : M ≃ N) : Space M ≃ₗᵢ[ℂ] Space N :=
  occupationReindex (Finsupp.equivCongrLeft e.symm)

theorem occupationWeight_equivMapDomain (e : M ≃ N) (d : Occupation M) :
    occupationWeight (Finsupp.equivMapDomain e d) = occupationWeight d := by
  simp [occupationWeight, occupationFactorial, Finsupp.prod_equivMapDomain]

variable [DecidableEq M] [DecidableEq N]

@[simp] theorem modeRename_ket (e : M ≃ N) (d : Occupation M) :
    modeRename e (occupationKet d) = occupationKet (Finsupp.equivMapDomain e d) := by
  apply lp.ext
  funext a
  simp only [modeRename, occupationReindex_apply, occupationKet_apply,
    Finsupp.equivCongrLeft_apply]
  have h : Finsupp.equivMapDomain e.symm a = d ↔ a = Finsupp.equivMapDomain e d :=
    (Finsupp.equivCongrLeft e).symm_apply_eq
  simp only [h]

theorem modeRename_polynomial (e : M ≃ N) (p : MvPolynomial M ℂ) :
    modeRename e (polynomialVector p) = polynomialVector (rename e p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial d a =>
    rw [polynomialVector_monomial, map_smul, modeRename_ket,
      rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain,
      polynomialVector_monomial, occupationWeight_equivMapDomain]

/-- Split the physical sites and then regroup the left and right banks of each group. -/
def splitModes (n m : ℕ) : PhysicalModes (n + m) ≃ PhysicalModes n ⊕ PhysicalModes m :=
  let e : Fin (n + m) × Fin 2 ≃ (Fin n × Fin 2) ⊕ (Fin m × Fin 2) :=
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
      (Equiv.sumProdDistrib (Fin n) (Fin m) (Fin 2))
  (Equiv.sumCongr e e).trans
    (Equiv.sumSumSumComm (Fin n × Fin 2) (Fin m × Fin 2)
      (Fin n × Fin 2) (Fin m × Fin 2))

@[simp] theorem splitModes_left_first (n m : ℕ) (r : Fin n) (i : Fin 2) :
    splitModes n m (Sum.inl (Fin.castAdd m r, i)) = Sum.inl (Sum.inl (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

@[simp] theorem splitModes_right_first (n m : ℕ) (r : Fin n) (i : Fin 2) :
    splitModes n m (Sum.inr (Fin.castAdd m r, i)) = Sum.inl (Sum.inr (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

@[simp] theorem splitModes_left_second (n m : ℕ) (r : Fin m) (i : Fin 2) :
    splitModes n m (Sum.inl (Fin.natAdd n r, i)) = Sum.inr (Sum.inl (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

@[simp] theorem splitModes_right_second (n m : ℕ) (r : Fin m) (i : Fin 2) :
    splitModes n m (Sum.inr (Fin.natAdd n r, i)) = Sum.inr (Sum.inr (r, i)) := by
  simp [splitModes, Equiv.sumSumSumComm]

theorem pairPolynomial_split (n m : ℕ) (i j : Fin 2) :
    rename (splitModes n m) (pairPolynomial (n + m) i j) =
      rename Sum.inl (pairPolynomial n i j) + rename Sum.inr (pairPolynomial m i j) := by
  simp only [pairPolynomial, map_sum, map_mul, rename_X]
  rw [Fin.sum_univ_add]
  simp only [splitModes_left_first, splitModes_right_first,
    splitModes_left_second, splitModes_right_second]

theorem coupling_copyMatrix_split (n m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    rename (splitModes n m) (coupling (copyMatrix (n + m) A)) =
      rename Sum.inl (coupling (copyMatrix n A)) +
        rename Sum.inr (coupling (copyMatrix m A)) := by
  simp only [coupling_copyMatrix, map_sum, map_smul, pairPolynomial_split,
    smul_add, Finset.sum_add_distrib]

end CVQKD.Fock


