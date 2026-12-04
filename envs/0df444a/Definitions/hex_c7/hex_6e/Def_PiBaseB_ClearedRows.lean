-- Prove2me | Definitions.hex_c7.hex_6e.Def_PiBaseB_ClearedRows
-- name    : PiBaseB_ClearedRows
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:01:53.72539+00:00
-- url     : https://prove2.me/theorems/c76e04e6-5087-53c1-a97a-f9fef5021e07
-- title:
--   Labels, coefficients, and costs of the cleared rows
-- statement:
--   With the row denominators cleared, each row is expanded in finitely many labeled vectors. These definitions give the center factors, vector coordinates, scalar coefficients, allowed labels, and their arithmetic costs.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix

/-- Coordinate of a fixed row vector, independent of the output derivative. -/
noncomputable def centerFactor {m : ℕ} (z : Fin m → ℂ)
    (a : Fin m →₀ ℕ) (α : Fin m → ℕ) : ℂ :=
  ∏ i, ((α i).choose (a i) : ℂ) * z i ^ (α i - a i)

/-- Integer exponent charged to a vector label. -/
def cost {m : ℕ} (n : Fin m → ℕ) (a : Fin m → ℕ) : ℕ := ∑ i, n i * a i

/-- The horizontal vector depends on j, a, l and the column only. -/
noncomputable def vectorCoordinate {m : ℕ} (p : Fin m → ℤ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) : ℂ :=
  (h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * (2 * Complex.I * (p i : ℂ))) a α

/-- The scalar depends on the row and the label and is independent of the column. -/
noncomputable def clearedScalar {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) : ℂ :=
  if l ≤ s then
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) * (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff (s - l)
  else 0

/-- The full label simplex used simultaneously for every selected column. -/
noncomputable def labels {m : ℕ} (w : Fin m → ℝ) (H : ℝ) : Finset (Fin m →₀ ℕ) :=
  (realWeightedSimplex w H).map Finsupp.equivFunOnFinite.symm.toEmbedding

open MatrixArithmetic

end PiNormality.ClearedRows


