-- Prove2me | Definitions.hex_82.hex_13.Def_QED_M032_Banded
-- name    : QED_M032_Banded
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-03T19:43:57.126289+00:00
-- url     : https://prove2.me/theorems/8213f130-5a7b-530b-93a0-4dd60a340909
-- title:
--   QED-M032: the banded layout of a padded thin-product instance
-- statement:
--   **The banded layout of a padded thin-product instance.**
--
--   The pruned five-term recursion of Theorem 5.1 of Tomar reads the rows of $X$ in bands and the columns of $Y$ in bands: a row band of $X$ is a contiguous group of rows, a column band of $Y$ is a contiguous group of columns, and a tile is a row band together with a column band.  The platform encoding `PadInst.enc` stores both matrices row-major, so the column bands of $Y$ are strided.
--
--   This definition records the transposed layout that a separate layout pass produces before the recursion starts.  For a padded instance $x$ with matrices $X\in\mathbb Z^{N\times D}$ and $Y\in\mathbb Z^{D\times N}$ and pair list $W$:
--
--   * `rowMajorX x` is the list of the words $\mathrm{zig}(X_{ik})$ in row-major order, $(i,k)\mapsto iD+k$; it is the same list that occurs in the encoding of $x$.
--   * `colMajorY x` is the list of the words $\mathrm{zig}(Y_{kj})$ in column-major order, $(k,j)\mapsto jD+k$, so a column band of $Y$ is a contiguous range of this list.
--   * `bandedEnc x` is the header $[N,D,|W|]$, followed by `rowMajorX x`, followed by `colMajorY x`, followed by the flattened pair list.
--
--   The layout has exactly the same length as `PadInst.enc x` and contains exactly the same words, only with the entries of $Y$ transposed.  The two children of `thin_prod_offline_algorithm_recursion_padded` are the layout pass, which writes this list, and the arithmetic core, which reads it and computes the requested entries.
--
--   **Formalization Note** The transpose is the identity on $X$; only the $DN$ words of $Y$ are reordered.  `bandedEnc_length` records the length equality, which is what makes the word-size bound of the core phase follow from that of the layout phase.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16: the row bands of X and the column bands of Y that the pruned five-term recursion walks, and the transposed layout of Y that makes a column band contiguous.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding

/-!
# QED-M032: the banded layout of a padded instance

The pruned five-term recursion of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive
the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5,
reads the rows of `X` in bands and the columns of `Y` in bands: the row bands of `X` are
contiguous groups of rows, the column bands of `Y` are contiguous groups of columns, and a tile is
a row band together with a column band.  The encoding `ThinInst.enc` of the platform stores both
matrices row-major, so the column bands of `Y` are strided.  A word-RAM program that walks a
column band of `Y` therefore either pays a stride or transposes `Y` once.

This file records the transposed layout of a padded instance.  It is the input of the recursion
phase after a separate layout pass has run:

* `rowMajorX x` is the row-major encoding of the `N × D` matrix `X` (the same list that occurs in
  `PadInst.enc`);
* `colMajorY x` is the column-major encoding of the `D × N` matrix `Y`, so that a column band of
  `Y` is a contiguous range of this list;
* `bandedEnc x` is `[N, D, #pairs]`, then `rowMajorX x`, then `colMajorY x`, then the pair list.

The layout has exactly the same length as the encoding of `x` and contains the same words, only
with the entries of `Y` reordered by transposition.  The two children
`thin_prod_offline_algorithm_recursion_padded_layout` and
`thin_prod_offline_algorithm_recursion_padded_core` of the target
`thin_prod_offline_algorithm_recursion_padded` are the layout pass and the arithmetic core that
consumes this layout.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- The row-major encoding of the `N × D` matrix `X` of a padded instance: entry `(i, k)` at
position `i * D + k`.  This is the same list that occurs in `PadInst.enc`. -/
def rowMajorX {ε : ℝ} {K : ℕ} (x : PadInst ε K) : List ℕ :=
  (List.range (x.N * x.D)).map (fun t => wrInt (x.X (t / x.D) (t % x.D)))

/-- The column-major encoding of the `D × N` matrix `Y` of a padded instance: entry `(k, j)` at
position `j * D + k`.  A column band of `Y` is therefore a contiguous range of this list. -/
def colMajorY {ε : ℝ} {K : ℕ} (x : PadInst ε K) : List ℕ :=
  (List.range (x.N * x.D)).map (fun t => wrInt (x.Y (t % x.D) (t / x.D)))

/-- The banded layout of a padded instance: the header, the row-major encoding of `X`, the
column-major encoding of `Y`, and the pair list.  It is the encoding of `x` with `Y` transposed. -/
def bandedEnc {ε : ℝ} {K : ℕ} (x : PadInst ε K) : List ℕ :=
  [x.N, x.D, x.pairs.length] ++ rowMajorX x ++ colMajorY x ++ wrPairs x.pairs

/-- The length of the flattened pair list. -/
theorem wrPairs_length : ∀ l : List (ℕ × ℕ), (wrPairs l).length = 2 * l.length
  | [] => rfl
  | p :: l => by
      simp only [wrPairs, List.length_cons]
      rw [wrPairs_length l]
      omega

@[simp] theorem rowMajorX_length {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (rowMajorX x).length = x.N * x.D := by
  simp [rowMajorX]

@[simp] theorem colMajorY_length {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (colMajorY x).length = x.N * x.D := by
  simp [colMajorY]

/-- The banded layout has the same length as the encoding of the instance. -/
theorem bandedEnc_length {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (bandedEnc x).length = x.enc.length := by
  simp only [bandedEnc, PadInst.enc, List.length_append, List.length_cons,
    List.length_nil, rowMajorX_length, colMajorY_length, List.length_map,
    List.length_range, wrPairs_length]
  rw [Nat.mul_comm x.D x.N]

/-- The header of the banded layout. -/
theorem bandedEnc_take_three {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (bandedEnc x).take 3 = [x.N, x.D, x.pairs.length] := by
  simp [bandedEnc]

/-- The body of the banded layout after the header. -/
theorem bandedEnc_drop_three {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    (bandedEnc x).drop 3 = rowMajorX x ++ colMajorY x ++ wrPairs x.pairs := by
  simp [bandedEnc]

/-- The encoding of `x` is the header followed by the row-major encodings of `X` and `Y` and the
pair list. -/
theorem enc_eq_header_append {ε : ℝ} {K : ℕ} (x : PadInst ε K) :
    x.enc = [x.N, x.D, x.pairs.length] ++ rowMajorX x ++
      (List.range (x.D * x.N)).map (fun t => wrInt (x.Y (t / x.N) (t % x.N))) ++
      wrPairs x.pairs := by
  simp [PadInst.enc, rowMajorX]

end

end OpenProblems.QEDM032


