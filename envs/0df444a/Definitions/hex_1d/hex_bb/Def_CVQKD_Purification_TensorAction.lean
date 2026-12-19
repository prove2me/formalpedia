-- Prove2me | Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
-- name    : CVQKD_Purification_TensorAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:59.996543+00:00
-- url     : https://prove2.me/theorems/1dbbd8d9-85a6-512c-aa69-91da07995a20
-- title:
--   CVQKD definitions for Purification / TensorAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.TensorAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `blockUnitary` (1 declaration in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.TensorAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/TensorAction.lean#L37-L46

import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

def blockUnitary (U : Matrix.unitaryGroup M ℂ) (V : Matrix.unitaryGroup N ℂ) :
    Matrix.unitaryGroup (M ⊕ N) ℂ :=
  ⟨Matrix.fromBlocks U.val 0 0 V.val, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.fromBlocks U.val 0 0 V.val)ᴴ * Matrix.fromBlocks U.val 0 0 V.val = 1
    have hU : U.valᴴ * U.val = 1 := U.property.1
    have hV : V.valᴴ * V.val = 1 := V.property.1
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hU, hV,
      Matrix.fromBlocks_one]⟩

end CVQKD.Purification


