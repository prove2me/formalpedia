-- Prove2me | Definitions.hex_33.hex_bc.Def_CVQKD_Invariant_OrbitChart
-- name    : CVQKD_Invariant_OrbitChart
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:10.389625+00:00
-- url     : https://prove2.me/theorems/33bc3eff-d69d-5c81-a2a0-3b607abf0284
-- title:
--   CVQKD definitions for Invariant / OrbitChart
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.OrbitChart` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `canonicalColumns_split`, `canonicalColumns_transpose_mul`, `rowSplit`, `topChart`, `topChart_canonical` (5 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.OrbitChart` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/OrbitChart.lean#L10-L34

import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Reindex

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

def rowSplit (n : ℕ) (hn : 2 ≤ n) : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

def topChart (n : ℕ) (hn : 2 ≤ n) (C : Columns n) : Matrix (Fin 2) (Fin 2) ℂ :=
  (C.submatrix (rowSplit n hn) id).toRows₁

theorem canonicalColumns_split (n : ℕ) (hn : 2 ≤ n) :
    (canonicalColumns n).submatrix (rowSplit n hn) id = fromRows 1 0 := by
  ext r i
  rcases r with r | r
  · simp [canonicalColumns, rowSplit, Matrix.one_apply, Fin.ext_iff]
  · have hri : 2 + r.val ≠ i.val := by omega
    simp [canonicalColumns, rowSplit, hri]

@[simp] theorem topChart_canonical (n : ℕ) (hn : 2 ≤ n) :
    topChart n hn (canonicalColumns n) = 1 := by
  rw [topChart, canonicalColumns_split, toRows₁_fromRows]

theorem canonicalColumns_transpose_mul (n : ℕ) (hn : 2 ≤ n) :
    (canonicalColumns n).transpose * canonicalColumns n = 1 := by
  have h := submatrix_mul_equiv (canonicalColumns n).transpose (canonicalColumns n)
    id (rowSplit n hn) id
  rw [← transpose_submatrix, canonicalColumns_split, transpose_fromRows,
    fromCols_mul_fromRows] at h
  simpa using h.symm

end CVQKD.Invariant


