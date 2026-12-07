-- Prove2me | Definitions.hex_21.hex_90.Def_WeilConjectures_TraceFormula_LevelSystemHeavy
-- name    : WeilConjectures_TraceFormula_LevelSystemHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:04:48.432314+00:00
-- url     : https://prove2.me/theorems/219082ff-2786-51c2-9308-d3a14c9b1f2f
-- title:
--   The ℓ-adic alternating trace equals the rational one
-- statement:
--   For a level system bounded in degrees $\le N$, the alternating sum of the traces of the $m$-th power of Frobenius on rational cohomology equals the ℓ-adic alternating trace on the limit complex (`altTrace_rat`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_TraceFormula_LevelSystem`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
import Theorems.hex_f0.hex_01.Thm_WeilConjectures_TraceFormula_MatCx_Hendo_pow
import Theorems.hex_10.hex_31.Thm_WeilConjectures_TraceFormula_MatCx_sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ℓ-adic alternating trace equals the rational one -/

noncomputable section

open CategoryTheory Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ → ℕ}

namespace LevelSystem

variable (S : LevelSystem ℓ r)

theorem altTrace_rat (N : ℕ) (hN : ∀ i, N < i → r i = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (N + 1),
      (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] (S.Cq.H i) (MatCx.Hendo S.Φq_endo i ^ m) =
      algebraMap ℤ_[ℓ] ℚ_[ℓ] (S.altTraceZ N m) := by
  have h := WeilConjectures.TraceFormula.MatCx.sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo (S.Φq_endo.pow m) N hN
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [← MatCx.Hendo_pow S.Φq_endo i m], ← h, altTraceZ,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, AddMonoidHom.map_trace, Matrix.map_pow]

end LevelSystem

end WeilConjectures.TraceFormula


