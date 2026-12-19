-- Prove2me | Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
-- name    : CVQKD_Invariant_Configurations
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:39.216255+00:00
-- url     : https://prove2.me/theorems/55df9393-6eee-5c6d-81ba-6aa7e7455f9a
-- title:
--   CVQKD definitions for Invariant / Configurations
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.Configurations` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Columns`, `canonicalColumns`, `configuration`, `transposeUnit` (4 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.Configurations` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Configurations.lean#L11-L84

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

abbrev Columns (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ

def configuration (n : ℕ) (C D : Columns n) : PhysicalModes n → ℂ :=
  Sum.elim (fun ri => C ri.1 ri.2) (fun rj => D rj.1 rj.2)

def canonicalColumns (n : ℕ) : Columns n :=
  fun r i => if r.val = i.val then 1 else 0

def transposeUnit (n : ℕ) (g : GeneralLinearModes n) : GeneralLinearModes n where
  val := (g : Matrix (Fin n) (Fin n) ℂ).transpose
  inv := (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose
  val_inv := by simp [← Matrix.transpose_mul]
  inv_val := by simp [← Matrix.transpose_mul]

end CVQKD.Invariant


