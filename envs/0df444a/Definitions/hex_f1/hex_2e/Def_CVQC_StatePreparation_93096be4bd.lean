-- Prove2me | Definitions.hex_f1.hex_2e.Def_CVQC_StatePreparation_93096be4bd
-- name    : CVQC_StatePreparation_93096be4bd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:23:13.815409+00:00
-- url     : https://prove2.me/theorems/f12e8c3b-fee8-5d9c-b535-5c510ef48acb
-- title:
--   Source Pristine Raw Sector Order
-- statement:
--   - **Source Pristine Raw Sector Order.** On a common raw source background, resolve the original copied orientation and checked tag word before averaging the first axes and pristine replies. The same original minority cutoff applies to every first-axis and first-reply choice.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourcePristineRawSectorOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineRawSectorOrder.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineRawSectorOrder.lean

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

import Definitions.hex_f6.hex_79.Def_CVQC_StatePreparation_b141ed48fe
import Definitions.hex_7b.hex_8f.Def_CVQC_GraphState_b433f16e2a



set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass Distillation
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- On a common raw source background, resolve the original copied
orientation and checked tag word before averaging the first axes and
pristine replies. The same original minority cutoff applies to every
first-axis and first-reply choice. -/
theorem nativeSourcePristineRawSector_order {S : QFHEScheme} {κ L r : ℕ} [NeZero r]
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    {A C Y : Type*} [Fintype A] [Fintype C] [AddCommMonoid Y] [Module ℝ Y]
    (hFull : windows.before.length = r*r)
    (path : A → C → NativeSourceLowFixedPath P S κ L windows family)
    (hKeep : ∀ a c, r*r ≤ ((path a c).log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (t weight : ℝ)
    (read : A → C → (Fin (r*r) → Bool) → (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
      RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → Y) :
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let ok := (Finset.univ : Finset (Fin (r*r) → Bool)).filter
      (fun s => (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t)
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    weight • (∑ a : A, ∑ c : C,
      (path a c).smallOrientationFold hFull (hKeep a c) input hInput marks t (read a c)) =
    ∑ s ∈ ok, W • ∑ tags : Tags, weight • ∑ a : A, ∑ c : C,
      let log := ((path a c).log (r*r)).withCheckedTags r marks tags
      let ρ := NativeMeasurement.NativeSourceLowFixedPath.canonicalOrientationDensity (path a c) hFull (hKeep a c) marks s tags
      read a c s tags log ρ := by
  intro input hInput ok W Tags
  let cell (a : A) (c : C) (s : Fin (r*r) → Bool) (tags : Tags) :=
    read a c s tags (((path a c).log (r*r)).withCheckedTags r marks tags)
      (NativeMeasurement.NativeSourceLowFixedPath.canonicalOrientationDensity (path a c) hFull (hKeep a c) marks s tags)
  have hCell (a : A) (c : C) :
      (path a c).smallOrientationFold hFull (hKeep a c) input hInput marks t (read a c) =
        ∑ s ∈ ok, W • ∑ tags : Tags, cell a c s tags := rfl
  simp only [hCell]
  change weight • (∑ a : A, ∑ c : C, ∑ s ∈ ok, W • ∑ tags : Tags, cell a c s tags) =
    ∑ s ∈ ok, W • ∑ tags : Tags, weight • ∑ a : A, ∑ c : C, cell a c s tags
  simp only [Finset.smul_sum,smul_smul,mul_comm weight W]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := ok)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := ok)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset Tags))]
  exact Finset.sum_comm

end QSampVerif.HNTest.NativeLabel


