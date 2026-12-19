-- Prove2me | Definitions.hex_39.hex_df.Def_CVQC_CCZ_83f7e73131
-- name    : CVQC_CCZ_83f7e73131
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:40:50.471246+00:00
-- url     : https://prove2.me/theorems/39df3851-6a12-5dca-ba3b-d3464adad138
-- title:
--   CCZ Native Use Coordinate Layout
-- statement:
--   - **CCZ Native Use Coordinate Layout.** A fixed coordinate witness for proofs of a local use-bank operator. Only the injective placement is used by that operator.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeUseCoordinateLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseCoordinateLayout.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeUseCoordinateLayout.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06



set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

/-- A fixed coordinate witness for proofs of a local use-bank operator.
Only the injective placement is used by that operator. -/
noncomputable def nativeUseCoordinateLayout (v : ℕ) :
    Σ ambient, CCZGlobalPreparationLayout v 1 ambient [] [] := by
  let jobs := cczGlobalJobs 1 [] []
  let tapes : List Str := List.replicate jobs.length []
  let π : Equiv.Perm (Fin (3*7^v)) := Equiv.refl _
  let plans := preparationRosterPlans v 1 0 π jobs tapes
  let copies := mbqcVerifierCopies 0 0 0 plans
  let keys : List Str := List.replicate (copies.map MBQCVerifierCopy.terminalRounds).sum []
  exact ⟨mbqcPlanVertices plans, {
    bits := 0
    base := 0
    sourceRounds := 0
    π := π
    tapes := tapes
    keys := keys
    tapes_length := by change jobs.length = tapes.length; simp [tapes]
    dataFits := by change 0 + mbqcPlanVertices plans ≤ mbqcPlanVertices plans; simp
    keysFit := by change (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length; simp [keys] }⟩

/-- The single internal node of the depth-one coordinate witness. -/
def nativeUseCoordinateNode : CCZTreeNode 1 :=
  ⟨0, (0 : Fin 1)⟩

end QSampVerif.TriorthogonalCCZ


