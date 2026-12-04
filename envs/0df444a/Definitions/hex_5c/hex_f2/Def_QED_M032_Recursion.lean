-- Prove2me | Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
-- name    : QED_M032_Recursion
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-03T18:31:58.333154+00:00
-- url     : https://prove2.me/theorems/5cf24f22-fff2-5217-a159-bbd6e6703391
-- title:
--   QED-M032: implementation-level operation count of the pruned recursion
-- statement:
--   **The implementation-level operation count of the pruned five-term recursion.**
--
--   `offlineCost` records the asymptotic operation profile of the pruned five-term recursion: the
--   number of visited leaves times `O(L²)` operations, the band encodings and the setup.  A concrete
--   word-RAM implementation does not realize that profile exactly: it first reads its whole input, and
--   it spends fixed constant factors on each of the three phases (the five-term tensor has five
--   children per level, the recursion is run on two halves, the output is copied down).
--
--   `recursionWork` is the operation count of such an implementation, written with explicit constants:
--
--   * `scanOps N D |W| = 2 * (N*D + D*N + 2*|W| + 4)` is the cost of reading the encoding: one pass
--     over each matrix and one pass over the pair list, each word read twice;
--   * `4 * leafOps` covers the recursion, with four operations per unit of the paper's leaf profile;
--   * `2 * encodingOps` covers the band encodings;
--   * `2 * setupOps` covers the re-indexing maps, the good-set lists, the tiling and the output
--     locations.
--
--   The companion lemma `recursionWork_le_offlineCost` shows that this count is at most
--   `6 * offlineCost` for every instance with `N ≥ 1` and `D ≥ 2`, so a program running within
--   `recursionWork` also runs within `O(offlineCost)`.  This separates the algorithmic existence
--   statement from the constant-factor bookkeeping: the implementation child only has to meet its own
--   concrete operation count, and the bookkeeping child is a statement about the two cost functions.
-- source:
--   The operation profile of Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, pp. 14-16, made explicit for a word-RAM implementation: input scan plus constant factors on the leaf, encoding and setup terms of Definitions.Def_QED_M032_OfflineConstruction.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction

/-!
# QED-M032: the implementation-level operation count of the pruned recursion

`offlineCost` records the asymptotic operation profile of the pruned five-term recursion: the
number of visited leaves times `O(L²)` operations, the band encodings and the setup.  A concrete
word-RAM implementation does not realize that profile exactly: it first reads its whole input, and
it spends fixed constant factors on each of the three phases (the five-term tensor has five
children per level, the recursion is run on two halves, the output is copied down).

`recursionWork` is the operation count of such an implementation, written with explicit constants:

* `scanOps` is the cost of reading the encoding, `2 * (N*D + D*N + 2*|W| + 4)` words (one pass over
  each matrix and one pass over the pair list, each read twice: once to locate and once to use);
* `4 * leafOps` covers the recursion, with four operations per unit of the paper's leaf profile;
* `2 * encodingOps` covers the band encodings, with two operations per unit of the paper's profile;
* `2 * setupOps` covers the re-indexing maps, the good-set lists, the tiling and the output
  locations.

The lemma `recursionWork_le_offlineCost` (proved together with the implementation) shows that this
implementation-level count is at most a fixed constant multiple of `offlineCost`, so a program
running within `recursionWork` also runs within `O(offlineCost)`.  Splitting the algorithmic
existence statement from this constant-factor bookkeeping keeps the two obligations separate: the
implementation child only has to meet its own concrete operation count, and the bookkeeping child
is a statement about the two cost functions alone.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- The number of words the implementation reads: the three-word header, the two matrices and the
requested pairs, each read twice (once to locate, once to use). -/
def scanOps (N D pairs : ℕ) : ℝ :=
  2 * ((N * D : ℝ) + (D * N : ℝ) + 2 * (pairs : ℝ) + 4)

/-- The implementation-level operation count of the pruned five-term recursion: the input scan plus
fixed constant factors on the three phases of `offlineCost`. -/
def recursionWork (c y : ℝ) (N D pairs : ℕ) : ℝ :=
  scanOps N D pairs + 4 * leafOps c y N D + 2 * encodingOps c N D + 2 * setupOps c N D pairs

end

end OpenProblems.QEDM032


