-- Prove2me | Definitions.hex_49.hex_1a.Def_WeilConjectures_TraceFormula_GaussianEliminationComplexComplement
-- name    : WeilConjectures_TraceFormula_GaussianEliminationComplexComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:42.171157+00:00
-- url     : https://prove2.me/theorems/491abe05-054a-5554-a50a-b59a9c517292
-- title:
--   Rank count for Gaussian elimination in a matrix complex
-- statement:
--   Removing an invertible pivot from a matrix complex lowers the rank in the pivot's degree (`card_Ix_self`) and does not increase the other ranks (`card_Ix_le`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_GaussianEliminationComplex`, holding declarations of the same source module that the published file lacks.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_e0.hex_f3.Def_WeilConjectures_TraceFormula_GaussianEliminationComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rank count for Gaussian elimination in a matrix complex -/

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.TraceFormula

universe u

namespace Elim

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r) {i : ℕ}
  (a : Fin (r (i + 1))) (b : Fin (r i)) (v : R)

variable {a b}

lemma card_Ix_self : Fintype.card (Ix a b i) < r i := by
  have := Fintype.card_subtype_lt (p := keep a b i) (x := b) (by simp [keep_self])
  simpa using this

lemma card_Ix_le (j : ℕ) : Fintype.card (Ix a b j) ≤ r j := by
  have := Fintype.card_subtype_le (keep a b j)
  simpa using this

variable (a b)

variable {C a b v}

variable (hv : v * C.d i a b = 1)
include hv

end Elim

end WeilConjectures.TraceFormula.Minimal


