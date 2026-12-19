-- Prove2me | Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
-- name    : CVQKD_Invariant_ModeRegrouping
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:17.828994+00:00
-- url     : https://prove2.me/theorems/ff9220e7-eeea-5b6d-9ed4-2452dae51b97
-- title:
--   CVQKD definitions for Invariant / ModeRegrouping
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.ModeRegrouping` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `abMatrix`, `passiveMatrix_regroupABCopy`, `regroupABCopy` (3 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.ModeRegrouping` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/ModeRegrouping.lean#L10-L35

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Mathlib.Tactic.FinCases

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

/-- Target left bank is (A,B); target right bank is (A′,B′). Thus
c₁=A, c₂=B′, d₁=B, d₂=A′. This is a mode permutation, not a tensor assumption. -/
def regroupABCopy (n : ℕ) : PhysicalModes n ≃ (Fin n × Fin 2) ⊕ (Fin n × Fin 2) where
  toFun := Sum.elim
    (fun ri => if ri.2 = 0 then Sum.inl (ri.1,0) else Sum.inr (ri.1,1))
    (fun rj => if rj.2 = 0 then Sum.inl (rj.1,1) else Sum.inr (rj.1,0))
  invFun := Sum.elim
    (fun ri => if ri.2 = 0 then Sum.inl (ri.1,0) else Sum.inr (ri.1,0))
    (fun rj => if rj.2 = 0 then Sum.inr (rj.1,1) else Sum.inl (rj.1,1))
  left_inv := by
    rintro (⟨r,i⟩ | ⟨r,i⟩) <;> fin_cases i <;> rfl
  right_inv := by
    rintro (⟨r,i⟩ | ⟨r,i⟩) <;> fin_cases i <;> rfl

def abMatrix (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun si rj => if si.2 = rj.2 then (if rj.2 = 0 then U si.1 rj.1 else conj (U si.1 rj.1)) else 0

/-- The conjugate copy acts on (A′,B′) by (conjugate U,U). -/
theorem passiveMatrix_regroupABCopy (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    (passiveMatrix n U).submatrix (regroupABCopy n).symm (regroupABCopy n).symm =
      Matrix.fromBlocks (abMatrix n U) 0 0 ((abMatrix n U).map (starRingEnd ℂ)) := by
  ext si rj
  rcases si with ⟨s,i⟩ | ⟨s,i⟩ <;> rcases rj with ⟨r,j⟩ | ⟨r,j⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [passiveMatrix, regroupABCopy, abMatrix, Matrix.kronecker]

end CVQKD.Invariant


