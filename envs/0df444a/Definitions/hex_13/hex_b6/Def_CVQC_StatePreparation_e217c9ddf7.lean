-- Prove2me | Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
-- name    : CVQC_StatePreparation_e217c9ddf7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:07:13.464046+00:00
-- url     : https://prove2.me/theorems/13b67c72-1f11-5b71-80fd-a68ccfe68f3b
-- title:
--   HN Native Defect Families
-- statement:
--   - **HN Native Defect Families.** The paper's three ordered G/B pairs. The Boolean is true for a good branch and false for a bad branch.
--   - **RSP Honest MBQC Input State.** Read the verifier's initial keys and the original chronological preparation descriptions into the product used by the later MBQC rounds.
--   - **RSP Honest Tag Conditional Bound.** Condition on setup and the unretained branch. The actual counter event is independent of the selected preparation data, so the continuation bound multiplies the source-prefix pass probability.
--   - **HN Native Defect Branches.** Each side in the bilinear expansion is the corresponding measured branch of the complete binary G/B circuit, with its marker cleared.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNNativeDefectFamilies](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDefectFamilies.lean), [Lem_QSampVerif_RSPHonestMBQCInputState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestMBQCInputState.lean), [Lem_QSampVerif_RSPHonestTagConditionalBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagConditionalBound.lean), [Lem_QSampVerif_HNNativeDefectBranches](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDefectBranches.lean), [Lem_QSampVerif_HNNativePreparationInstrument](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativePreparationInstrument.lean), [Lem_QSampVerif_RSPFreshScratch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFreshScratch.lean), [Lem_QSampVerif_RSPHonestTagAveraged](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagAveraged.lean), [Lem_QSampVerif_RSPMBQCInputModeLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCInputModeLaw.lean), [Lem_QSampVerif_HNNativeDefectOperators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDefectOperators.lean), [Lem_QSampVerif_RSPHonestSourceCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestSourceCompleteness.lean), [Lem_QSampVerif_HNNativeSourceChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSourceChronology.lean), [Lem_QSampVerif_NativeSourceRawGoodOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRawGoodOperator.lean), [Lem_QSampVerif_RSPClassicalExecution](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPClassicalExecution.lean), [Lem_QSampVerif_RSPCompactMBQCHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCompactMBQCHandoff.lean), [Lem_QSampVerif_HNNativeConditionalDrift](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeConditionalDrift.lean), [Lem_QSampVerif_NativeSourceFilteredDefect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFilteredDefect.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeDefectFamilies.lean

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

import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDefectFamilies


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The paper's three ordered G/B pairs. The Boolean is true for a good
branch and false for a bad branch. -/
def sourceDefectPair (i : Fin 3) : Bool × Bool :=
  ![(true, false), (false, true), (false, false)] i

noncomputable def nativeDefectSide {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (r : SourceRecord S κ L first) : QState (regularTagWidth n) :=
  let u := retainedSourceRecord S κ L first B prep anchor axes decode false r
  let g := retainedSourceRecord S κ L first B prep anchor axes decode true r
  if good then g else u - g

/-- A single coherence term before its outer native channel, retaining the
old decoded answer as its classical label. -/
noncomputable def nativeLabelledDefectPair {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (pair : Fin 3) : RetainedLabelBlocks n :=
  fun v => ∑ r : SourceRecord S κ L first,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let left := nativeDefectSide S κ L first B prep anchor axes decode (sourceDefectPair pair).1 r
      let right := nativeDefectSide S κ L first B prep anchor axes decode (sourceDefectPair pair).2 r
      retainedLayoutMatrix (Matrix.vecMulVec left (star right))
    else 0

private theorem cvqcPrivate1_vecMulVec_real_sub_good {A : Type*} (u g : A → ℂ) :
    Matrix.vecMulVec u (star u) - Matrix.vecMulVec g (star g) =
      Matrix.vecMulVec g (star (u - g)) + Matrix.vecMulVec (u - g) (star g) +
        Matrix.vecMulVec (u - g) (star (u - g)) := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.sub_apply, star_sub]
  ring

theorem nativeLabelledSource_sub_good {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) :
    nativeLabelledSource S κ L first B prep anchor axes decode false -
        nativeLabelledSource S κ L first B prep anchor axes decode true =
      ∑ pair : Fin 3, nativeLabelledDefectPair S κ L first B prep anchor axes decode pair := by
  funext label
  simp only [Pi.sub_apply, Fin.sum_univ_three, Pi.add_apply, nativeLabelledSource, nativeLabelledDefectPair,
    sourceDefectPair, nativeDefectSide, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : label = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [h, if_true]
    let u := retainedSourceRecord S κ L first B prep anchor axes decode false r
    let g := retainedSourceRecord S κ L first B prep anchor axes decode true r
    exact congrArg retainedLayoutMatrix (cvqcPrivate1_vecMulVec_real_sub_good u g)
  · simp [h]

noncomputable def forcedDefectPairDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19)
    (decode : RSPFirstDecoder) (pair : Fin 3) : RetainedDensity n :=
  sourceAxisMean fun axes =>
    forgetRetainedLabel n (nativeLabelledDefectPair S κ L first B prep anchor (forcedSourceAxes i axes) decode pair)

theorem forcedSource_sub_good {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19)
    (decode : RSPFirstDecoder) :
    physicalRetainedForcedDensity S κ L first B prep anchor i -
        physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode =
      ∑ pair : Fin 3, forcedDefectPairDensity S κ L first B prep anchor i decode pair := by
  unfold physicalRetainedForcedDensity physicalRetainedForcedGoodDensity forcedDefectPairDensity sourceAxisMean
  rw [← smul_sub, ← Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have h := congrArg (forgetRetainedLabel n) (nativeLabelledSource_sub_good S κ L first B prep anchor
    (forcedSourceAxes i a) decode)
  simp only [map_sub, map_sum, forget_nativeLabelledSource, Bool.false_eq_true, if_false, if_true] at h
  exact h

/-- Average the native twirl continuation and reconstruct the requested output label. -/
noncomputable def defectOuterMap (n : ℕ) (axes : Fin 9 → Axis) (i : Fin 19) (b : Bool) :
    RetainedDensity n →ₗ[ℝ] RetainedLabelBlocks n :=
  (measureRetainedLabel n axes).comp (((1 / 2 : ℝ)^i.val) •
    ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins))

/-- The literal 120-term family uses old labels, reconstructed labels, or
the appropriate native twirl prefix on a forced-axis request. -/
noncomputable def nativeSourceDefectFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (f : SourceDefectFamily) : RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let pair := nativeLabelledDefectPair S κ L first B prep anchor axes decode f.2
    if f.1.2 then measureRetainedLabel n axes (forgetRetainedLabel n pair) else pair
  | some i =>
    defectOuterMap n axes i f.1.2 (forcedDefectPairDensity S κ L first B prep anchor i decode f.2)

private theorem cvqcPrivate1_sum_nativeSourceDefectFamilies {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) :
    let R := nativeLabelledSource S κ L first B prep anchor axes decode false
    let G := nativeLabelledSource S κ L first B prep anchor axes decode true
    let F := forgetRetainedLabel n
    let J := measureRetainedLabel n axes
    let diff (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i -
      physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode
    (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceDefectFamily S κ L first B prep anchor axes decode f) =
      ((R - G) - J (F (R - G))) + J (∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val (diff i)) := by
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient, Option.isSome_none, Bool.false_eq_true, if_true, if_false,
      mul_one, neg_one_smul, one_smul, nativeSourceDefectFamily]
    let A (p : Fin 3) := nativeLabelledDefectPair S κ L first B prep anchor axes decode p
    let F := forgetRetainedLabel n
    let J := measureRetainedLabel n axes
    have hA : (∑ p, A p) = _ := (nativeLabelledSource_sub_good S κ L first B prep anchor axes decode).symm
    calc
      _ = -J (F (∑ p, A p)) + ∑ p, A p := by simp only [map_sum, Finset.sum_neg_distrib]; rfl
      _ = _ := by rw [hA]; abel
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient, Option.isSome_some, Bool.false_eq_true, if_true, if_false,
      neg_one_mul, one_mul, nativeSourceDefectFamily]
    let V (p : Fin 3) := forcedDefectPairDensity S κ L first B prep anchor i decode p
    let C (b : Bool) := defectOuterMap n axes i b
    let D := physicalRetainedForcedDensity S κ L first B prep anchor i -
      physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode
    let J := measureRetainedLabel n axes
    let E (b : Bool) := ((1 / 2 : ℝ)^i.val) •
      ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins) D
    have hV : (∑ p, V p) = D := (forcedSource_sub_good S κ L first B prep anchor i decode).symm
    have hC (b : Bool) : C b D = J (E b) := by
      simp only [C, defectOuterMap, J, E, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    calc
      _ = (-(1 / 2 : ℝ)) • C true (∑ p, V p) + (1 / 2 : ℝ) • C false (∑ p, V p) := by
        simp only [map_sum, Finset.smul_sum]; rfl
      _ = (-(1 / 2 : ℝ)) • C true D + (1 / 2 : ℝ) • C false D := by rw [hV]
      _ = (1 / 2 : ℝ) • (C false D - C true D) := by module
      _ = J ((1 / 2 : ℝ) • (E false - E true)) := by
        rw [J.map_smul, J.map_sub (E false) (E true), ← hC false, ← hC true]
      _ = _ := (congrArg J (nativeSourceTwirlTerm_eq n i D)).symm

/-- Section 12's literal finite expansion. The remainder is the outcome-forgotten
CPA comparison, and all 120 families have exactly their paper coefficients. -/
theorem nativeSourceDefect_120 {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (reference : Question 9) :
    let R := nativeLabelledSource S κ L first B prep anchor axes decode false
    let refDensity := physicalRetainedSourceDensity S κ L first B prep anchor reference
    let requestedDensity := physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes)
    let alternate (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl refDensity) =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f •
        nativeSourceDefectFamily S κ L first B prep anchor axes decode f) +
      J ((requestedDensity - refDensity) + ∑ i, T i (refDensity - alternate i)) := by
  dsimp only
  rw [cvqcPrivate1_sum_nativeSourceDefectFamilies]
  exact nativeSourceDefect_decomposition S κ L first B prep anchor axes decode reference

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestMBQCInputState


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Read the verifier's initial keys and the original chronological
preparation descriptions into the product used by the later MBQC rounds. -/
def rspMBQCPaddedInput (log : RSPAttemptLog) (m : ℕ) (tape : Str) : QState m :=
  fun x => ∏ i : Fin m,
    let u := (log.retained.reverse.map rspComputationLabel).getD i.val (.computational false)
    let key := (rspMBQCKeyList log m tape).getD i.val (0, 0)
    (padXT key.1 key.2 *ᵥ u.unpadded) (x i)

/-- The first computation vertices in the public MBQC order, before the
private label is rewritten as an initial X/T key. -/
def rspIdealRoutedComputationPrefix (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r * r) : QState m :=
  fun x => ∏ i : Fin m,
    let record := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
    sourceTagAmplitude (record.axes 0, record.label 0) (x i)

theorem rspIdealRoutedComputation_eq_prefix (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) :
    rspIdealRoutedComputation log hKeep = rspIdealRoutedComputationPrefix log hKeep (Nat.le_refl _) := by
  funext x
  have h := (rspTagVertexOrder r).prod_comp (fun i : Fin (r * r) =>
    let p := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)
    sourceTagAmplitude (p.axes 0, p.label 0) (x i))
  simpa only [rspIdealRoutedComputation, rspIdealRoutedComputationPrefix, Equiv.symm_apply_apply,
    Fin.castLE_refl] using h

/-- The actual private key replay represents each retained computation
wire by exactly its original state, including both computational and
equatorial preparations and with no unresolved relative phase. -/
theorem rspIdealRoutedComputationPrefix_keyed (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r * r) (tape : Str) :
    let ψ := rspIdealRoutedComputationPrefix log hKeep hM
    let expected := rspMBQCPaddedInput log m tape
    Matrix.vecMulVec ψ (star ψ) = Matrix.vecMulVec expected (star expected) := by
  let record (i : Fin m) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
  let labels := log.retained.reverse.map rspComputationLabel
  let keys := rspMBQCKeyList log m tape
  let label (i : Fin m) := labels.getD i.val (.computational false)
  let key (i : Fin m) := keys.getD i.val (0, 0)
  let seed (i : Fin m) := rspInitialPadSeedAt tape i.val
  have hLabel (i : Fin m) : label i = rspComputationLabel (record i) := by
    have hi : i.val < log.retained.length := i.isLt.trans_le (hM.trans hKeep)
    unfold label labels record keptAtTagVertex
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_reverse, List.length_map] using hi), List.getElem_map]
    simp only [Equiv.apply_symm_apply, Fin.val_castLE]
    rfl
  have hKey (i : Fin m) : key i = rspInitialPadKeyOfCoins (label i) (seed i) := by
    unfold key keys rspMBQCKeyList
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_range, List.length_map] using i.isLt),
      List.getElem_map, List.getElem_range]
  have hSite (i : Fin m) :
      Matrix.vecMulVec (sourceTagAmplitude ((record i).axes 0, (record i).label 0))
          (star (sourceTagAmplitude ((record i).axes 0, (record i).label 0))) =
        Matrix.vecMulVec (padXT (key i).1 (key i).2 *ᵥ (label i).unpadded)
          (star (padXT (key i).1 (key i).2 *ᵥ (label i).unpadded)) := by
    rw [sourceTagAmplitude_density, hKey, hLabel]
    have h := sourceTagState_initialPad ((record i).axes 0) ((record i).label 0) ((seed i) 0)
      (ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail (seed i))))
    dsimp only at h
    rw [computationSiteLabel_record (record i)] at h
    exact h
  ext x y
  simp only [rspIdealRoutedComputationPrefix, rspMBQCPaddedInput, Matrix.vecMulVec_apply, Pi.star_apply,
    star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => congrFun (congrFun (hSite i) (x i)) (y i)

/-- Unused square-grid vertices can be traced out. The active prefix has
exactly the initial density specified by the verifier's real key list. -/
theorem rspIdealRoutedComputation_active (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r * r) (tape : Str) :
    let ψ := rspIdealRoutedComputation log hKeep
    let expected := rspMBQCPaddedInput log m tape
    referenceMarginal (Fin.castLEEmb hM) (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec expected (star expected) := by
  let e := Fin.castLEEmb hM
  let ψ := rspIdealRoutedComputation log hKeep
  let base := rspIdealRoutedComputationPrefix log hKeep hM
  let entry (i : Fin (r * r)) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)
  let amp (i : Fin (r * r)) := sourceTagAmplitude ((entry i).axes 0, (entry i).label 0)
  let rest (x : Qubits (r * r)) :=
    ∏ i ∈ (Finset.univ : Finset (Fin (r * r))).filter (fun i => i ∉ Set.range e), amp i (x i)
  have hFinset : (Finset.univ : Finset (Fin m)).map e = Finset.univ.filter (fun i => i ∈ Set.range e) := by
    ext j
    simp [Set.mem_range]
  have hFactor (x : Qubits (r * r)) : ψ x = base (x ∘ e) * rest x := by
    have hFull : ψ x = ∏ i, amp i (x i) := by
      rw [show ψ = rspIdealRoutedComputationPrefix log hKeep (Nat.le_refl _) from
        rspIdealRoutedComputation_eq_prefix log hKeep]
      simp only [rspIdealRoutedComputationPrefix, Fin.castLE_refl, amp, entry]
    have hFirst : base (x ∘ e) =
        ∏ i ∈ (Finset.univ : Finset (Fin (r * r))).filter (fun i => i ∈ Set.range e), amp i (x i) := by
      rw [← hFinset, Finset.prod_map]
      rfl
    rw [hFull, hFirst]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ Set.range e)
      (fun i => amp i (x i))).symm
  have hRest (x : Qubits (r * r)) (j : Fin m) (bit : Bool) :
      rest (Function.update x (e j) bit) = rest x := by
    apply Finset.prod_congr rfl
    intro i hi
    have h : i ≠ e j := fun he => (Finset.mem_filter.mp hi).2 ⟨j, he.symm⟩
    rw [Function.update_of_ne h]
  have hNorm : bornWeight base = 1 :=
    bornWeight_qubit_product (fun i => amp (e i)) (fun i => sourceTagAmplitude_bornWeight _ _)
  change referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = _
  rw [referenceMarginal_of_product e base rest ψ hFactor hRest hNorm,
    show bornWeight ψ = 1 from rspIdealRoutedComputation_norm log hKeep, Complex.ofReal_one, one_smul]
  exact rspIdealRoutedComputationPrefix_keyed log hKeep hM tape

/-- The actual report projection of the ideal routed branch hands the
active MBQC vertices the literal privately keyed state with that branch
weight. The retained padding and all Bell coordinates are spectators. -/
theorem rspIdealRoutedReply_activeMBQC {n m : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hM : m ≤ r * r)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw tape : Str) :
    let step := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
    let out := (rspTagVertexOrder r).symm.toEmbedding.trans output
    let active := (Fin.castLEEmb hM).trans out
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let ψ : QState n := fun x => if step.outW.map x = raw then runLayered step.circ input x else 0
    let expected := rspMBQCPaddedInput log m tape
    referenceMarginal active (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec expected (star expected) := by
  have h := rspIdealRoutedReply_marginal log hKeep hb hn bank output hOutput unused hUnused raw
  dsimp only at h ⊢
  rw [← referenceMarginal_trans, h]
  have hScale {X Y : ℕ} (e : Fin X ↪ Fin Y) (a : ℂ)
      (ρ : Matrix (Qubits Y) (Qubits Y) ℂ) :
      referenceMarginal e (a • ρ) = a • referenceMarginal e ρ := by
    ext u v
    simp only [referenceMarginal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hScale, rspIdealRoutedComputation_active log hKeep hM tape]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagConditionalBound


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval
open scoped Classical Matrix

noncomputable section

private theorem cvqcPrivate3_sum_split_outside {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
    (e : J ↪ I) (f : (I → X) → ℝ) :
    (∑ a : I → X, f a) =
      ∑ o : Outside e → X, ∑ a : J → X, f ((splitAlong e).symm (a, o)) := by
  let E : (I → X) ≃ (J → X) × (Outside e → X) := splitAlong e
  exact (E.symm.sum_comp f).symm.trans (by rw [Fintype.sum_prod_type, Finset.sum_comm])

private theorem cvqcPrivate3_prod_split_outside {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : J ↪ I) (f : I → ℝ) :
    (∏ i, f i) = (∏ o : Outside e, f o.val) * ∏ j : J, f (e j) := by
  let _ : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
  let range := Equiv.ofInjective e e.injective
  have h : (∏ j : J, f (e j)) = ∏ i : Set.range e, f i.val := range.prod_comp (fun i => f i.val)
  rw [h, mul_comm]
  exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) f).symm

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

def HonestRSPSchedule.counterDrawMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) : ℝ :=
  let log := d.attemptDrawLog C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup a
  if rspAttemptChecks C₀ depth modes.length log then
    ∏ i, bornWeight (d.attemptDrawState C₀ depth modes setup a i) else 0

def HonestRSPSchedule.continuationDrawMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (a : Fin d.attempts → d.AttemptDraw S κ L) : ℝ :=
  let log := d.attemptDrawLog C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup a
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let states := d.attemptDrawState C₀ depth modes setup a
  if rspAttemptChecks C₀ depth modes.length log then
    (∏ i : Outside keep, bornWeight (states i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (effect log) (d.retainedProduct keep states s)).re else 0

def HonestRSPSchedule.tagDrawMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (a : Fin d.attempts → d.AttemptDraw S κ L) : ℝ :=
  d.continuationDrawMass C₀ depth modes setup hKeep (rspRetainedTagEffect r) a

/-- Condition on setup and the unretained branch. The actual counter event
is independent of the selected preparation data, so the continuation bound
multiplies the source-prefix pass probability. -/
theorem HonestRSPSchedule.continuationDrawMass_sum_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (γ : ℝ)
    (hPass : ∀ o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L,
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedContinuationSum C₀ depth modes setup hKeep o effect) :
    γ * (∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a) ≤
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let D := d.AttemptDraw S κ L
  let X := ((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))
  let Counter := d.counterDrawMass (S := S) (κ := κ) (L := L) C₀ depth modes setup
  let Test := d.continuationDrawMass (S := S) (κ := κ) (L := L) C₀ depth modes setup hKeep effect
  change γ * (∑ a, Counter a) ≤ ∑ a, Test a
  rw [cvqcPrivate3_sum_split_outside keep Counter, cvqcPrivate3_sum_split_outside keep Test, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  let draw (a : RSPTagVertex r → D) := (splitAlong keep).symm (a, o)
  let dummy : RSPTagVertex r → D := fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false))
  let stats (a : RSPTagVertex r → D) := d.attemptDrawLog C₀ depth modes decode setup (draw a)
  let ψ (a : RSPTagVertex r → D) := d.attemptDrawState C₀ depth modes setup (draw a)
  let W := ∏ i : Outside keep, bornWeight (ψ dummy i.val)
  have hNonneg : 0 ≤ W := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDraw (a : RSPTagVertex r → D) (i : Outside keep) : draw a i.val = draw dummy i.val :=
    (splitAlong_unselected keep (a, o) i).trans (splitAlong_unselected keep (dummy, o) i).symm
  have hSelected (a : RSPTagVertex r → D) (v : RSPTagVertex r) : draw a (keep v) = a v :=
    splitAlong_selected keep _ v
  have hStats (a : RSPTagVertex r → D) :
      rspAttemptChecks C₀ depth modes.length (stats a) = rspAttemptChecks C₀ depth modes.length (stats dummy) := by
    apply d.attemptDrawChecks_congr C₀ depth modes decode setup (draw a) (draw dummy) _ hCal
    intro i hi
    have hn : i ∉ Set.range keep := by
      rintro ⟨v, rfl⟩
      rw [d.setupKept_isPrep C₀ depth modes.length setup hKeep v] at hi
      contradiction
    exact hDraw a ⟨i, hn⟩
  have hOutside (a : RSPTagVertex r → D) : (∏ i : Outside keep, bornWeight (ψ a i.val)) = W := by
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg bornWeight (d.attemptDrawState_eq C₀ depth modes setup (draw a) (draw dummy) i.val (hDraw a i))
  let wgt (v : RSPTagVertex r) (a : D) := bornWeight (d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) a)
  have hLocal (a : RSPTagVertex r → D) (v : RSPTagVertex r) :
      bornWeight (ψ a (keep v)) = wgt v (a v) := by
    change bornWeight (d.attemptDrawState C₀ depth modes setup (draw a) (keep v)) = _
    rw [hPrep (draw a) v, hSelected]
  let observe (a : RSPTagVertex r → D) :=
    ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (effect (stats a)) (d.retainedProduct keep (ψ a) s)).re
  have hC (a : RSPTagVertex r → D) : Counter (draw a) =
      if rspAttemptChecks C₀ depth modes.length (stats dummy) then W * ∏ v, wgt v (a v) else 0 := by
    unfold Counter HonestRSPSchedule.counterDrawMass
    change (if rspAttemptChecks C₀ depth modes.length (stats a) then ∏ i, bornWeight (ψ a i) else 0) = _
    rw [hStats, cvqcPrivate3_prod_split_outside keep, hOutside a]
    simp only [hLocal]
  have hT (a : RSPTagVertex r → D) : Test (draw a) =
      if rspAttemptChecks C₀ depth modes.length (stats dummy) then W * observe a else 0 := by
    unfold Test HonestRSPSchedule.continuationDrawMass
    change (if rspAttemptChecks C₀ depth modes.length (stats a) then
      (∏ i : Outside keep, bornWeight (ψ a i.val)) * observe a else 0) = _
    rw [hStats, hOutside]
  change γ * (∑ a, Counter (draw a)) ≤ ∑ a, Test (draw a)
  simp only [hC, hT]
  cases h : rspAttemptChecks C₀ depth modes.length (stats dummy)
  · simp
  · simp only [if_true, ← Finset.mul_sum]
    have hProd : (∑ a : RSPTagVertex r → D, ∏ v, wgt v (a v)) = X ^ (r * r) := by
      refine (Fintype.prod_sum wgt).symm.trans ?_
      trans ∏ _ : RSPTagVertex r, X
      · apply Finset.prod_congr rfl
        intro v _
        exact d.preparationDrawState_sum (d.setupKeptAxes C₀ depth modes setup hKeep v)
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_congr (rspTagVertexOrder r), Fintype.card_fin]
    have hSum : (∑ a : RSPTagVertex r → D, observe a) = d.selectedContinuationSum C₀ depth modes setup hKeep o effect := by
      unfold observe HonestRSPSchedule.selectedContinuationSum
      rw [Fintype.sum_prod_type]
    rw [hProd, hSum, ← mul_assoc, mul_comm γ W, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPass o) hNonneg

theorem HonestRSPSchedule.tagDrawMass_sum_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (γ : ℝ)
    (hPass : ∀ o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L,
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o) :
    γ * (∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a) ≤
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.tagDrawMass C₀ depth modes setup hKeep a :=
  d.continuationDrawMass_sum_lower C₀ depth modes setup hKeep hCal hPrep (rspRetainedTagEffect r) γ hPass

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDefectBranches


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

/-- Each side in the bilinear expansion is the corresponding measured
branch of the complete binary G/B circuit, with its marker cleared. -/
theorem nativeDefectSide_physical {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (good : Bool) :
    let lab := oldSourceLabel S κ L first axes decode r
    let ψ := retainedSourceRecord S κ L first B prep anchor axes decode false r
    let C := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    (fun p => let x := (retainedLayoutBasis n).symm p
      if x (retainedDefectWire n) then 0
      else runLayered C ψ (Function.update x (retainedDefectWire n) good)) =
      (fun p => nativeDefectSide S κ L first B prep anchor axes decode good r ((retainedLayoutBasis n).symm p)) := by
  let lab := oldSourceLabel S κ L first axes decode r
  let u := sourceSignedRecord S κ L first B prep anchor axes r
  let ψ := retainedSignedDataChart n u
  have hClean (x : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
      (h : x (cleanWire (n + 1) regularTagCount j) = true) : ψ x = 0 :=
    retainedSignedDataChart_clean u x j h
  have hInput : retainedSourceRecord S κ L first B prep anchor axes decode false r = ψ := rfl
  have hRun := retainedDefectCircuit_projector axes (preparationBits lab) ψ hClean good
  dsimp only [lab] at hRun
  dsimp only
  rw [hInput, hRun]
  have hRaw : (fun p => ψ ((retainedLayoutBasis n).symm p)) = retainedLayoutState n u := rfl
  have hEval (z : MinusBasis 9 (Qubits n) → ℂ) :
      (fun p => retainedSignedDataChart n z ((retainedLayoutBasis n).symm p)) = retainedLayoutState n z := rfl
  have hGood : (fun p => retainedSourceRecord S κ L first B prep anchor axes decode true r
      ((retainedLayoutBasis n).symm p)) =
      sourceExtractionProjector axes (preparationBits (oldSourceLabel S κ L first axes decode r))
        (RetainedMemory n) *ᵥ retainedLayoutState n u := by
    simp only [retainedSourceRecord, if_true]
    rw [hEval]
    exact retainedLayoutState_projector axes (oldSourceLabel S κ L first axes decode r) u
  have hOld : (fun p => retainedSourceRecord S κ L first B prep anchor axes decode false r
      ((retainedLayoutBasis n).symm p)) = retainedLayoutState n u := rfl
  cases good
  · simp only [Bool.false_eq_true, if_false, Matrix.sub_mulVec, Matrix.one_mulVec, hRaw]
    rw [← hGood]
    change retainedLayoutState n u - _ = _
    rw [← hOld]
    rfl
  · simp only [if_true, hRaw, ← hGood]
    simp only [nativeDefectSide, if_true]

/-- Keeping both measured G/B outcomes preserves the original branch mass.
This also includes a bad or good outcome that is subsequently assigned abort. -/
theorem nativeDefectSide_total_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) :
    bornWeight (nativeDefectSide S κ L first B prep anchor axes decode false r) +
      bornWeight (nativeDefectSide S κ L first B prep anchor axes decode true r) =
      bornWeight (retainedSourceRecord S κ L first B prep anchor axes decode false r) := by
  let lab := oldSourceLabel S κ L first axes decode r
  let u := sourceSignedRecord S κ L first B prep anchor axes r
  let P := canonicalPreparationProjector (Qubits n) axes lab
  obtain ⟨hP, hP₂⟩ := canonicalPreparationProjector_projector (Qubits n) axes lab
  change Pᴴ = P at hP
  change P * P = P at hP₂
  have hQ : (1 - P)ᴴ = 1 - P := by simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have hQ₂ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂, sub_self, sub_zero]
  have hMass := bornWeight_control_projection_split (1 - P) P hQ hP hQ₂ hP₂ (sub_add_cancel 1 P) u
  calc
    _ = bornWeight (retainedSignedDataChart n ((1 - P) *ᵥ u)) +
        bornWeight (retainedSignedDataChart n (P *ᵥ u)) := by
      simp only [nativeDefectSide, retainedSourceRecord, if_true, Bool.false_eq_true, if_false,
        Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
      rfl
    _ = _ := by
      simp only [retainedSignedDataChart_bornWeight, retainedSourceRecord, Bool.false_eq_true, if_false]
      exact hMass

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativePreparationInstrument


set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 70000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker ComplexOrder

/-- Common records for either of the two physical alternatives at a defective
source call. The unused half has the zero Kraus operator. -/
abbrev NativePreparationRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) :=
  SourceRecord S κ L first ⊕ (IdealTwirlCoins × SourceRecord S κ L first)

noncomputable def nativePreparationOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) :
    NativePreparationRecord S κ L first → Matrix (RetainedBasis n) (Qubits n) ℂ :=
  if ideal then Sum.elim (fun _ => 0) (nativeIdealBranchOperator S κ L first B anchor axes reference v)
  else Sum.elim (nativeRealBranchOperator S κ L first B anchor axes decode v) (fun _ => 0)

private theorem cvqcPrivate5_sum_conjTranspose_mul_sum {A B I J : Type*} [Fintype B] [Fintype I] [Fintype J]
    (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ) :
    (∑ s : I ⊕ J, ((Sum.elim K L) s)ᴴ * (Sum.elim K L) s) =
      (∑ i, (K i)ᴴ * K i) + ∑ j, (L j)ᴴ * L j := by
  rw [Fintype.sum_sum_type]
  rfl

private theorem cvqcPrivate5_krausApply_sum {A B I J : Type*} [Fintype A] [Fintype I] [Fintype J]
    (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    krausApply (Sum.elim K L) ρ = krausApply K ρ + krausApply L ρ := by
  unfold krausApply
  rw [Fintype.sum_sum_type]
  rfl

private theorem cvqcPrivate5_krausFamily_sumLeft {A B V I J : Type*} [Fintype B] [Fintype V] [Fintype I] [Fintype J]
    [DecidableEq A] (K : V → I → Matrix B A ℂ) (hK : IsKrausFamily (fun p : V × I => K p.1 p.2)) :
    IsKrausFamily (fun p : V × (I ⊕ J) => Sum.elim (K p.1) (fun _ => 0) p.2) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type] at hK ⊢
  simp only [cvqcPrivate5_sum_conjTranspose_mul_sum, Matrix.conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
    add_zero, hK]

private theorem cvqcPrivate5_krausFamily_sumRight {A B V I J : Type*} [Fintype B] [Fintype V] [Fintype I] [Fintype J]
    [DecidableEq A] (K : V → J → Matrix B A ℂ) (hK : IsKrausFamily (fun p : V × J => K p.1 p.2)) :
    IsKrausFamily (fun p : V × (I ⊕ J) => Sum.elim (fun _ => 0) (K p.1) p.2) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type] at hK ⊢
  simp only [cvqcPrivate5_sum_conjTranspose_mul_sum, Matrix.conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
    zero_add, hK]

/-- Incoherent zero padding keeps the full instrument normalized for either
choice, so the selected outcome retains precisely its original weight. -/
theorem nativePreparationOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) :
    IsKrausFamily (fun p : Qubits 9 × NativePreparationRecord S κ L first =>
      nativePreparationOperator S κ L first B anchor axes reference decode ideal p.1 p.2) := by
  cases ideal
  · exact cvqcPrivate5_krausFamily_sumLeft (J := IdealTwirlCoins × SourceRecord S κ L first)
      (nativeRealBranchOperator S κ L first B anchor axes decode)
      (nativeRealBranchOperator_krausFamily S κ L first B anchor axes decode)
  · exact cvqcPrivate5_krausFamily_sumRight (I := SourceRecord S κ L first)
      (nativeIdealBranchOperator S κ L first B anchor axes reference)
      (nativeIdealBranchOperator_krausFamily S κ L first B anchor axes reference)

/-- An actual answer branch supplies the composable Section 13 operator on
arbitrary joint quantum memory, with prior and future reports kept as records. -/
noncomputable def nativePreparationInstrument {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) :
    SourceBranchInstrument (Qubits n) (RetainedBasis n) (NativePreparationRecord S κ L first) :=
  .ofAnswerFamily (nativePreparationOperator S κ L first B anchor axes reference decode ideal)
    (nativePreparationOperator_krausFamily S κ L first B anchor axes reference decode ideal) v

theorem nativePreparationInstrument_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op ρ =
      if ideal then nativeIdealSourceBranch S κ L first B anchor axes reference v ρ
      else nativeRealSourceBranch S κ L first B anchor axes decode v ρ := by
  cases ideal
  · change krausApply (Sum.elim (nativeRealBranchOperator S κ L first B anchor axes decode v)
      (fun _ : IdealTwirlCoins × SourceRecord S κ L first => 0)) ρ = _
    rw [cvqcPrivate5_krausApply_sum]
    simp only [nativeRealSourceBranch, krausApply, Matrix.zero_mul, Finset.sum_const_zero, add_zero, if_false,
      Bool.false_eq_true]
  · change krausApply (Sum.elim (fun _ : SourceRecord S κ L first => 0)
      (nativeIdealBranchOperator S κ L first B anchor axes reference v)) ρ = _
    rw [cvqcPrivate5_krausApply_sum]
    simp only [nativeIdealSourceBranch, krausApply, Matrix.zero_mul, Finset.sum_const_zero, zero_add, if_true]

/-- Equation (13.6) preserves every answer's weight and normalizes the sum
of the branches on arbitrary incoming states. -/
theorem nativePreparationInstrument_sum_trace {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ v : Qubits 9, (krausApply
      (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op ρ).trace) = ρ.trace :=
  SourceBranchInstrument.complete_sum_trace
    (nativePreparationOperator S κ L first B anchor axes reference decode ideal)
    (nativePreparationOperator_krausFamily S κ L first B anchor axes reference decode ideal) ρ

/-- Both choices admit the same uniform-answer rewrite for Fourier expansion. -/
theorem nativePreparationInstrument_uniform_answer {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let labelBlock (v : Qubits 9) := (Matrix.single v v (1 : ℂ)) ⊗ₖ krausApply
      (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op ρ
    (∑ v, labelBlock v) = (512 : ℂ) • ((1 / 512 : ℂ) • ∑ v, labelBlock v) := by
  dsimp only
  rw [smul_smul, show (512 : ℂ) * (1 / 512) = 1 by norm_num, one_smul]

/-- Both source choices realize the actual native experiment, with the
same answer boundary used by the physical source-defect expansion. -/
theorem nativePreparationInstrument_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) :
    let ψ := runLayered prep (zeroState n)
    krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op
      (Matrix.vecMulVec ψ (star ψ)) =
      if ideal then measureRetainedLabel n axes (nativeDephaseTwirl
        (physicalRetainedSourceDensity S κ L first B prep anchor reference)) v
      else nativeLabelledSource S κ L first B prep anchor axes decode false v := by
  dsimp only
  rw [nativePreparationInstrument_apply]
  cases ideal
  · exact nativeRealSourceBranch_actual S κ L first B prep anchor axes decode v
  · exact nativeIdealSourceBranch_actual S κ L first B prep anchor axes reference v

/-- The Section 13 operators are exactly the two summands of the physical
source difference, with no change of state, answer law, or register indexing. -/
theorem nativePreparationInstrument_defect {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (decode : RSPFirstDecoder) :
    let ψ := runLayered prep (zeroState n)
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    let refDensity := physicalRetainedSourceDensity S κ L first B prep anchor reference
    let alternative (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i
    let requested := physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes)
    (fun v => krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode false v).op ρ) -
      (fun v => krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode true v).op ρ) =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f •
        nativeSourceDefectFamily S κ L first B prep anchor axes decode f) +
      measureRetainedLabel n axes ((requested - refDensity) + ∑ i, T i (refDensity - alternative i)) := by
  dsimp only
  have hReal := funext (nativePreparationInstrument_actual S κ L first B prep anchor axes reference decode false)
  have hIdeal := funext (nativePreparationInstrument_actual S κ L first B prep anchor axes reference decode true)
  simp only [Bool.false_eq_true, if_false, if_true] at hReal hIdeal
  rw [hReal, hIdeal]
  exact nativeSourceDefect_120 S κ L first B prep anchor axes decode reference

/-- A native defective call has Section 13's Fourier mass bound after
arbitrary surrounding operations and record-dependent acceptance. The
register outside the actual source packet can be entangled with it. -/
theorem nativePreparationInstrument_fourier_joint_budget {n : ℕ} {G A B T R U : Type*}
    [AddCommGroup G] [Fintype G] [Fintype A] [Fintype B] [Fintype T] [Fintype R] [Fintype U]
    [DecidableEq A] [DecidableEq B] [DecidableEq T] [DecidableEq (RetainedBasis n)] (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (reference : Question 9) (decode : RSPFirstDecoder)
    (previous : SourceBranchInstrument A (T × Qubits n) R)
    (choose : G → R → Bool × ((Fin 9 → Axis) × Qubits 9))
    (later : G → R × NativePreparationRecord S κ L first → SourceBranchInstrument (T × RetainedBasis n) B U)
    (accept : (R × NativePreparationRecord S κ L first) × U → Bool)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1) :
    let operation (u : G) :=
      ((previous.thenBranch fun r =>
        let choice := choose u r
        (nativePreparationInstrument S κ L first next anchor choice.2.1 reference decode choice.1 choice.2.2)
          |>.withSpectator (T := T)).thenBranch (later u)).filter accept
    (∑ s, ∑ χ : AddChar G ℂ,
      refMass Ω (instrumentFourierCoeff (fun u => (operation u).op s) χ)) ≤ 1 := by
  dsimp only
  exact SourceBranchInstrument.fourier_joint_budget _ Ω hΩ hTrace

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFreshScratch


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

/-- Add the full fresh suffix to a selection of the original coordinates. -/
def appendScratchPlacement {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) : Fin (k + q) ↪ Fin (m + q) where
  toFun := Fin.addCases (fun i => Fin.castAdd q (e i)) (Fin.natAdd m)
  inj' := by
    intro a b he
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left] at he
        have hv : (e i).val = (e j).val := congrArg (fun z : Fin (m + q) => z.val) he
        exact congrArg (Fin.castAdd q) (e.injective (Fin.ext hv))
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        have hv := congrArg Fin.val he
        change (e i).val = m + j.val at hv
        exact (Nat.not_lt_of_ge (by omega) (e i).isLt).elim
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        have hv := congrArg Fin.val he
        change m + i.val = (e j).val at hv
        exact (Nat.not_lt_of_ge (by omega) (e j).isLt).elim
      | right j =>
        simp only [Fin.addCases_right] at he
        exact congrArg (Fin.natAdd k) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))

@[simp] theorem appendScratchPlacement_data {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) (i : Fin k) :
    appendScratchPlacement e q (Fin.castAdd q i) = Fin.castAdd q (e i) := by
  change Fin.addCases (motive := fun _ : Fin (k + q) => Fin (m + q))
    (fun j => Fin.castAdd q (e j)) (Fin.natAdd m) (Fin.castAdd q i) = _
  exact Fin.addCases_left i

@[simp] theorem appendScratchPlacement_scratch {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) (i : Fin q) :
    appendScratchPlacement e q (Fin.natAdd k i) = Fin.natAdd m i := by
  change Fin.addCases (motive := fun _ : Fin (k + q) => Fin (m + q))
    (fun j => Fin.castAdd q (e j)) (Fin.natAdd m) (Fin.natAdd k i) = _
  exact Fin.addCases_right i

/-- A prefix run may be embedded into a bigger core initialized with these
extra zero qubits. -/
def appendZeroState {m : ℕ} (ψ : QState m) (q : ℕ) : QState (m + q) :=
  fun x => ψ (x ∘ Fin.castAdd q) * zeroState q (x ∘ Fin.natAdd m)

/-- An embedded prefix round keeps the appended scratch exactly zero
after every literal measured outcome. -/
theorem remapStep_reply_appendZero {m : ℕ} (q : ℕ) (step : RoundStep m)
    (message : Str) (a : Qubits step.outW.length) (ψ : QState m) :
    let e : Fin m ↪ Fin (m + q) := Fin.castLEEmb (Nat.le_add_right m q)
    let moved := remapStep e step
    project moved.outW (outcomeRemap e step a)
      (runLayered moved.circ (loadX moved.inW (padEnc message) (appendZeroState ψ q))) =
    appendZeroState (project step.outW a (runLayered step.circ (loadX step.inW (padEnc message) ψ))) q := by
  let e : Fin m ↪ Fin (m + q) := Fin.castLEEmb (Nat.le_add_right m q)
  let split := wireSubsetBasisEquiv e
  let moved := remapStep e step
  let ψ' := appendZeroState ψ q
  let ψ₀ := project step.outW a (runLayered step.circ (loadX step.inW (padEnc message) ψ))
  let φ := project moved.outW (outcomeRemap e step a)
    (runLayered moved.circ (loadX moved.inW (padEnc message) ψ'))
  change φ = appendZeroState ψ₀ q
  funext x
  let u := x ∘ e
  let s := (split x).2
  let c := zeroState q (x ∘ Fin.natAdd m)
  have hx : split.symm (u, s) = x := split.symm_apply_apply x
  have hSlice : (fun v => ψ' (split.symm (v, s))) = c • ψ := by
    funext v
    let y := split.symm (v, s)
    have hy := split.apply_symm_apply (v, s)
    have hFirst : y ∘ Fin.castAdd q = v := congrArg Prod.fst hy
    have hTail : y ∘ Fin.natAdd m = x ∘ Fin.natAdd m := by
      funext i
      have hi : Fin.natAdd m i ∉ Set.range e := by
        rintro ⟨j, hj⟩
        have he := congrArg Fin.val hj
        change j.val = m + i.val at he
        have hLt := j.isLt
        omega
      exact congrFun (congrArg Prod.snd hy) ⟨Fin.natAdd m i, hi⟩
    change ψ (y ∘ Fin.castAdd q) * zeroState q (y ∘ Fin.natAdd m) = c * ψ v
    rw [hFirst, hTail, mul_comm]
  have hFiber := congrFun (remap_reply_fiber e step message a ψ' s) u
  change φ (split.symm (u, s)) = _ at hFiber
  rw [hx, hSlice] at hFiber
  rw [hFiber]
  have hLoad : loadX step.inW (padEnc message) (c • ψ) = c • loadX step.inW (padEnc message) ψ := rfl
  rw [hLoad, Steane.runLayered_smul]
  change project step.outW a (c • runLayered step.circ (loadX step.inW (padEnc message) ψ)) u = ψ₀ u * c
  unfold ψ₀ project
  split <;> simp [mul_comm]

private def cvqcPrivate6_appendScratchSpectators {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) :
    {j : Fin m // j ∉ Set.range e} ≃ {j : Fin (m + q) // j ∉ Set.range (appendScratchPlacement e q)} := by
  let append (j : {j : Fin m // j ∉ Set.range e}) :
      {j : Fin (m + q) // j ∉ Set.range (appendScratchPlacement e q)} :=
    ⟨Fin.castAdd q j.val, fun ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left u =>
        rw [appendScratchPlacement_data] at hi
        have hv : (e u).val = j.val.val := congrArg (fun z : Fin (m + q) => z.val) hi
        exact j.property ⟨u, Fin.ext hv⟩
      | right u =>
        rw [appendScratchPlacement_scratch] at hi
        have he := congrArg Fin.val hi
        change m + u.val = j.val.val at he
        have hj := j.val.isLt
        omega⟩
  refine Equiv.ofBijective append ⟨?_, ?_⟩
  · intro i j h
    exact Subtype.ext (Fin.ext (congrArg (fun p => p.val.val) h))
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left u =>
      refine ⟨⟨u, fun ⟨i, hi⟩ => hj ⟨Fin.castAdd q i, ?_⟩⟩, rfl⟩
      exact (appendScratchPlacement_data e q i).trans (congrArg (Fin.castAdd q) hi)
    | right u =>
      exact (hj ⟨Fin.natAdd k u, appendScratchPlacement_scratch e q u⟩).elim

/-- Tracing an extended core to the retained data and its fresh scratch
gives the old ordered marginal tensored with the exact all-zero scratch. -/
theorem referenceMarginal_appendZero {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) (ψ : QState m) :
    let full := appendZeroState ψ q
    let old := referenceMarginal e (Matrix.vecMulVec ψ (star ψ))
    referenceMarginal (appendScratchPlacement e q) (Matrix.vecMulVec full (star full)) =
      Matrix.of fun x y =>
        old (x ∘ Fin.castAdd q) (y ∘ Fin.castAdd q) *
          (zeroState q (x ∘ Fin.natAdd k) * star (zeroState q (y ∘ Fin.natAdd k))) := by
  let E := appendScratchPlacement e q
  let split := wireSubsetBasisEquiv e
  let split' := wireSubsetBasisEquiv E
  let off := cvqcPrivate6_appendScratchSpectators e q
  let S := {j : Fin m // j ∉ Set.range e} → Bool
  let T := {j : Fin (m+q) // j ∉ Set.range E} → Bool
  let extend : S ≃ T := Equiv.arrowCongr off (Equiv.refl Bool)
  let full := appendZeroState ψ q
  have hCore (u : Qubits (k + q)) (s : S) :
      split'.symm (u, extend s) ∘ Fin.castAdd q = split.symm (u ∘ Fin.castAdd q, s) := by
    let x := split'.symm (u, extend s)
    have hx := split'.apply_symm_apply (u, extend s)
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · funext i
      have h := congrFun (congrArg Prod.fst hx) (Fin.castAdd q i)
      change x (E (Fin.castAdd q i)) = u (Fin.castAdd q i) at h
      rw [appendScratchPlacement_data] at h
      exact h
    · funext i
      have h := congrFun (congrArg Prod.snd hx) (off i)
      change x (off i).val = (extend s) (off i) at h
      rw [show (extend s) (off i) = s i from congrArg s (off.symm_apply_apply i)] at h
      exact h
  have hScratch (u : Qubits (k + q)) (s : S) :
      split'.symm (u, extend s) ∘ Fin.natAdd m = u ∘ Fin.natAdd k := by
    let x := split'.symm (u, extend s)
    have hx := split'.apply_symm_apply (u, extend s)
    funext i
    have h := congrFun (congrArg Prod.fst hx) (Fin.natAdd k i)
    change x (E (Fin.natAdd k i)) = u (Fin.natAdd k i) at h
    rw [appendScratchPlacement_scratch] at h
    exact h
  have hAmp (u : Qubits (k + q)) (s : S) :
      full (split'.symm (u, extend s)) =
        ψ (split.symm (u ∘ Fin.castAdd q, s)) * zeroState q (u ∘ Fin.natAdd k) := by
    unfold full appendZeroState
    rw [hCore, hScratch]
  ext u v
  let coeff := zeroState q (u ∘ Fin.natAdd k) * star (zeroState q (v ∘ Fin.natAdd k))
  change (∑ s : T, full (split'.symm (u, s)) * star (full (split'.symm (v, s)))) =
    (∑ s : S, ψ (split.symm (u ∘ Fin.castAdd q, s)) * star (ψ (split.symm (v ∘ Fin.castAdd q, s)))) * coeff
  rw [← extend.sum_comp (fun s => full (split'.symm (u, s)) * star (full (split'.symm (v, s)))),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [hAmp, hAmp, star_mul]
  unfold coeff
  ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagAveraged


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def cvqcPrivate7_drawArrays (N : ℕ) (A B : Type) : ((Fin N → A) × (Fin N → B)) ≃ (Fin N → A × B) where
  toFun p i := (p.1 i, p.2 i)
  invFun p := (fun i => (p i).1, fun i => (p i).2)
  left_inv p := by cases p; rfl
  right_inv p := by funext i; rfl

private theorem cvqcPrivate7_sum_drawArrays {N : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (f : (Fin N → A × B) → ℝ) :
    (∑ a : Fin N → A, ∑ b : Fin N → B, f (fun i => (a i, b i))) = ∑ x, f x := by
  exact (Fintype.sum_prod_type (fun ab : (Fin N → A) × (Fin N → B) => f (fun i => (ab.1 i, ab.2 i)))).symm.trans
    ((cvqcPrivate7_drawArrays N A B).sum_comp f)

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

private def cvqcPrivate7_sectionTape (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L) : Str :=
  List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup, cipher))

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

omit [NeZero r] in
/-- With setup held fixed, averaging the actual source-only pass event is
the sum of the original counter predicate on the independent physical draws. -/
theorem HonestRSPSchedule.setup_counter_mass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (setup : Fin d.attempts → RSPAttemptSetupCoins bits) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
        (cvqcPrivate7_sectionTape d setup cipher) (rspAttemptChecks C₀ depth modes.length))
          (d.prover A) (2 * d.attempts) (some [true])) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let N := d.attempts
  let P := d.prover A
  let check := rspAttemptChecks C₀ depth modes.length
  rw [← cvqcPrivate7_sum_drawArrays (d.counterDrawMass C₀ depth modes setup)]
  apply Finset.sum_congr rfl
  intro cipher _
  let tape := cvqcPrivate7_sectionTape d setup cipher
  let msg := rspIndexedMessage S κ L bits C₀ depth modes tape
  have hRounds : 2 * N ≤ 2 * rspAttemptCount C₀ modes.length depth := by rw [show N = _ from hN]
  rw [rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape check P (2 * N) hRounds]
  let value (a : Path P 0 (2 * N)) :=
    let raw := (pathTranscript P msg 0 (2 * N) a).map Prod.snd
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
    if check log then bornWeight (pathState P msg 0 (2 * N) a (zeroState P.n)) else 0
  change (∑ a, value a) = _
  rw [← (d.sourcePaths A).sum_comp value]
  apply Finset.sum_congr rfl
  intro a _
  let draws (i : Fin N) : d.AttemptDraw S κ L := (cipher i, a i)
  let actual := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
    ((pathTranscript P msg 0 (2 * N) (d.sourcePaths A a)).map Prod.snd)
  let mass := bornWeight (pathState P msg 0 (2 * N) (d.sourcePaths A a) (zeroState P.n))
  let log := d.attemptDrawLog C₀ depth modes decode setup draws
  have hLog : actual = log := d.sourcePaths_log A S κ L bits C₀ depth modes decode tape msg a
  have hMass : mass = ∏ i, bornWeight (d.attemptDrawState C₀ depth modes setup draws i) :=
    d.sourcePaths_bornWeight A msg a
  change (if check actual then mass else 0) =
    if check log then ∏ i, bornWeight (d.attemptDrawState C₀ depth modes setup draws i) else 0
  rw [hLog, hMass]

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- With setup fixed, the literal adaptive source and tag interaction has
exactly the prepared draw masses used by the conditional hybrid. -/
theorem HonestRSPSchedule.setup_tag_mass_eq_of_effect (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
        (cvqcPrivate7_sectionTape d setup cipher)) (d.prover M.toTM2ComputableAux) (2 * d.attempts + 1) (some [true])) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.tagDrawMass C₀ depth modes setup hKeep a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let N := d.attempts
  let A := M.toTM2ComputableAux
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  rw [← cvqcPrivate7_sum_drawArrays (d.tagDrawMass C₀ depth modes setup hKeep)]
  apply Finset.sum_congr rfl
  intro cipher _
  let tape := cvqcPrivate7_sectionTape d setup cipher
  have h := d.fixedTape_retained_acceptance_of_effect M hTag S κ L bits C₀ depth modes decode tape hN hGrid
  dsimp only at h
  change _ = _ at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  let draws (i : Fin N) : d.AttemptDraw S κ L := (cipher i, a i)
  let log := d.attemptDrawLog C₀ depth modes decode setup draws
  let states := d.attemptDrawState C₀ depth modes setup draws
  let coins := d.attemptDrawCoins setup draws
  let replies := d.attemptDrawReplies draws
  let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
  have hCount : r * r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup draws).symm ▸ hKeep
  let mass (k : RSPTagVertex r ↪ Fin N) :=
    (∏ i : Outside k, bornWeight (states i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (rspRetainedTagEffect r log) (d.retainedProduct k states s)).re
  have hKept : rspTagChosenAttempts r log hCount hb.1 hb.2 = keep :=
    d.attemptDrawTagChosen_eq_setup C₀ depth modes decode setup draws hKeep
  change (if _h : rspAttemptChecks C₀ depth modes.length log = true then
    mass (rspTagChosenAttempts r log hCount hb.1 hb.2) else 0) =
      if rspAttemptChecks C₀ depth modes.length log then mass keep else 0
  rw [hKept]
  rfl

/-- Average a physical continuation once its conditional mass has been
identified with the bounded effect on the retained bank. The preparation
error is paid only for the kept attempts, after conditioning on the counter. -/
theorem HonestRSPSchedule.fairTape_continuation_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (post : Str → ℝ) (hPostNonneg : ∀ tape, 0 ≤ post tape)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hPostMass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length),
      (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
        post (List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup,cipher)))) =
        ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) (γ : ℝ)
    (hPrep : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (hPass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L),
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedContinuationSum C₀ depth modes setup hKeep o effect) :
    let P := d.prover M.toTM2ComputableAux
    let N := d.attempts
    let decode := sourceFirstDecoder sourceCircuit.code
    γ * rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) P (2 * N) (some [true])) ≤
      rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) => post (List.ofFn tape)) := by
  let A := M.toTM2ComputableAux
  let P := d.prover A
  let N := d.attempts
  let decode := sourceFirstDecoder sourceCircuit.code
  let check := rspAttemptChecks C₀ depth modes.length
  let prefixPass (tape : Str) := runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape check) P
    (2 * N) (some [true])
  let C (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) :=
    prefixPass (cvqcPrivate7_sectionTape d setup cipher)
  let T (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) :=
    post (cvqcPrivate7_sectionTape d setup cipher)
  have hConditional (setup : Fin N → RSPAttemptSetupCoins bits) :
      γ * (∑ a, C setup a) ≤ ∑ a, T setup a := by
    unfold C
    have hC : (∑ cipher, prefixPass (cvqcPrivate7_sectionTape d setup cipher)) =
        ∑ a : Fin N → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a :=
      d.setup_counter_mass_eq A C₀ depth modes hN setup
    rw [hC]
    by_cases hKeep :
        r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length
    · have hT : (∑ cipher, T setup cipher) =
          ∑ a : Fin N → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a :=
        hPostMass setup hKeep
      rw [hT]
      exact d.continuationDrawMass_sum_lower C₀ depth modes setup hKeep hCal (hPrep setup hKeep) effect γ (hPass setup hKeep)
    · have hZero (a : Fin N → d.AttemptDraw S κ L) : d.counterDrawMass C₀ depth modes setup a = 0 := by
        let log := d.attemptDrawLog C₀ depth modes decode setup a
        have hNeg : ¬check log = true := by
          intro hPass
          have hEnough := ((rspAttemptChecks_iff C₀ depth modes.length log hCal).mp hPass).1
          apply hKeep
          rw [← d.attemptDrawLog_retained_length C₀ depth modes decode setup a]
          exact hGrid.trans hEnough
        change (if check log then _ else _) = _
        rw [if_neg hNeg]
      simp only [hZero, Finset.sum_const_zero, mul_zero]
      exact Finset.sum_nonneg fun a _ => hPostNonneg _
  let e := rspCoinTapeSections S κ L bits N
  have hTapes (tape : Qubits (N * rspAttemptCoinWidth S κ L bits)) :
      cvqcPrivate7_sectionTape d (e tape).1 (e tape).2 = List.ofFn tape := by
    change List.ofFn (e.symm (e tape)) = _
    rw [Equiv.symm_apply_apply]
  have h := rspFairAverage_tape_lower S κ L bits N γ C T hConditional
  change γ * rspFairAverage (fun tape => prefixPass (List.ofFn tape)) ≤ rspFairAverage (fun tape => post (List.ofFn tape))
  have hC : (fun tape => C (e tape).1 (e tape).2) = fun tape => prefixPass (List.ofFn tape) :=
    funext fun tape => congrArg prefixPass (hTapes tape)
  have hT : (fun tape => T (e tape).1 (e tape).2) = fun tape => post (List.ofFn tape) :=
    funext fun tape => congrArg post (hTapes tape)
  change γ * rspFairAverage (fun tape => C (e tape).1 (e tape).2) ≤
    rspFairAverage (fun tape => T (e tape).1 (e tape).2) at h
  rw [hC, hT] at h
  exact h

/-- Take the uniform private-tape average of the literal source and tag
rounds. Setups with too few retained attempts contribute no counter-pass mass. -/
theorem HonestRSPSchedule.fairTape_tag_acceptance_lower_of_effect (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) (γ : ℝ)
    (hPrep : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (hPass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L),
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o) :
    let P := d.prover M.toTM2ComputableAux
    let N := d.attempts
    let decode := sourceFirstDecoder sourceCircuit.code
    γ * rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) P (2 * N) (some [true])) ≤
      rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])) :=
  d.fairTape_continuation_lower M C₀ depth modes
    (fun tape => runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code) tape)
      (d.prover M.toTM2ComputableAux) (2 * d.attempts + 1) (some [true]))
    (fun _ => runFrom_nonneg _ _ _ _ _ _ _) (rspRetainedTagEffect r)
    (d.setup_tag_mass_eq_of_effect M C₀ depth modes hTag hN hGrid) hN hGrid hCal γ hPrep hPass

theorem HonestRSPSchedule.retained_continuation_unscale (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : RSPRetainedEffectDependsOnLabels effect)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (γ : ℝ)
    (hBound : γ ≤ rspRetainedPreparationExperimentWith S κ L (d.localStep 0) ref
      (fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)) effect) :
    γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
      d.selectedContinuationSum C₀ depth modes setup hKeep o effect := by
  let x := ((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))
  let p := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  have hSum := d.selectedContinuationSum_eq C₀ depth modes setup hKeep o ref hRef effect hEffect hPrep
  change p ^ (r * r) * d.selectedContinuationSum C₀ depth modes setup hKeep o effect = _ at hSum
  rw [← hSum] at hBound
  have h := mul_le_mul_of_nonneg_right hBound (show 0 ≤ x ^ (r * r) by unfold x; positivity)
  have hCancel : p * x = 1 := by
    unfold p x
    field_simp
  rw [mul_right_comm, ← mul_pow, hCancel, one_pow, one_mul] at h
  exact h

theorem HonestRSPSchedule.retained_tag_unscale (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (γ : ℝ)
    (hBound : γ ≤ rspRetainedPreparationExperiment S κ L (d.localStep 0) ref
      (fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i))) :
    γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
      d.selectedTagSum C₀ depth modes setup hKeep o :=
  d.retained_continuation_unscale C₀ depth modes setup hKeep o ref hRef (rspRetainedTagEffect r)
    rspRetainedTagEffect_eq_labelLog hPrep γ hBound

theorem HonestRSPSchedule.setup_tag_mass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : SourceTagCompilerCorrect f) (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
        (cvqcPrivate7_sectionTape d setup cipher)) (d.prover M.toTM2ComputableAux) (2 * d.attempts + 1) (some [true])) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.tagDrawMass C₀ depth modes setup hKeep a :=
  d.setup_tag_mass_eq_of_effect M C₀ depth modes
    (d.tag.bellEffectCorrect M d.attempts hTag hBounds) hN hGrid setup hKeep

theorem HonestRSPSchedule.fairTape_tag_acceptance_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : SourceTagCompilerCorrect f) (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) (γ : ℝ)
    (hPrep : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (hPass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L),
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o) :
    let P := d.prover M.toTM2ComputableAux
    let N := d.attempts
    let decode := sourceFirstDecoder sourceCircuit.code
    γ * rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) P (2 * N) (some [true])) ≤
      rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])) :=
  d.fairTape_tag_acceptance_lower_of_effect M C₀ depth modes
    (d.tag.bellEffectCorrect M d.attempts hTag hBounds) hN hGrid hCal γ hPrep hPass

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCInputModeLaw


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Classical

noncomputable section

/-- The logical state prepared by the announced source mode, with the
verifier's private X/T pad left in the classical key list. -/
def RSPComputationMode.plain : RSPComputationMode → Bool → ℂ
  | .computational => Pi.single false 1
  | .equatorial => equatorialState 0

theorem computationSiteLabel_axis_plain (mode : RSPComputationMode) (choice : Fin 4) (b : Bool) :
    (computationSiteLabel (mode.axis choice) b).unpadded = mode.plain := by
  cases mode with
  | computational =>
    rw [show computationSiteLabel (RSPComputationMode.computational.axis choice) b = .computational b from
      rspComputationLabel_computational ⟨0,fun _ => RSPComputationMode.computational.axis choice,fun _ => b⟩ rfl]
    rfl
  | equatorial =>
    rw [show computationSiteLabel (RSPComputationMode.equatorial.axis choice) b = .equatorial (rspEquatorPhase choice b) from
      rspComputationLabel_equatorial
        ⟨0,fun _ => RSPComputationMode.equatorial.axis choice,fun _ => b⟩ choice rfl]
    rfl

theorem RSPCopyShape.inputMode_plain (color : Bool) {rows cols : ℕ} (r : Fin rows) (c : Fin cols) :
    (inputMode (some color) r.val c.val).plain = TrapCopy.vertexKet (TrapCopy.checkedVertex color (r,c)) := by
  change (if TrapCopy.checkedVertex color (r,c) then RSPComputationMode.equatorial else
    RSPComputationMode.computational).plain = _
  cases h : TrapCopy.checkedVertex color (r,c)
  · simp only [Bool.false_eq_true, if_false, RSPComputationMode.plain, TrapCopy.vertexKet]
    funext b
    cases b <;> simp
  · simp [RSPComputationMode.plain,TrapCopy.vertexKet]

/-- The source mode at a public row address is the private mode of
exactly that vertex, in the column-major emitted word. -/
theorem RSPCopyShape.modes_at (shape : RSPCopyShape) (r : Fin shape.rows) (c : Fin shape.columns) :
    shape.modes.getD (c.val*shape.rows+r.val) .computational = inputMode shape.trapColor r.val c.val := by
  rw [List.getD_eq_getElem?_getD,sourceMode_at shape r.isLt c.isLt]
  rfl

theorem rspCopyModes_planLength (plans : List MBQCCopyPlan) :
    (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
  rw [rspCopyModes_length]
  simp only [mbqcPlanVertices, List.map_map, Function.comp_def, MBQCCopyPlan.dimensions, MBQCDimensions.vertices]
  congr 1
  exact List.map_congr_left (fun p _ => Nat.mul_comm _ _)

/-- The chronological source-mode list agrees with the copy's private
choice at the shared address used by the verifier's key replay. -/
theorem rspCopyModes_at_plan (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (r : Fin plans[i].shape.rows) (c : Fin plans[i].shape.columns) :
    (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
        (mbqcPlanVertices (plans.take i.val) + c.val*plans[i].shape.rows+r.val) .computational =
      RSPCopyShape.inputMode plans[i].shape.trapColor r.val c.val := by
  let pre := plans.take i.val
  let rest := plans.drop (i.val+1)
  let shape := plans[i].shape
  let mode := rspCopyModes (pre.map MBQCCopyPlan.shape)
  let tail := rspCopyModes (rest.map MBQCCopyPlan.shape)
  have hSplit : plans = pre ++ plans[i] :: rest := by
    have h := List.take_append_drop (i.val+1) plans
    rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc,List.singleton_append] at h
    exact h.symm
  have hModes : rspCopyModes (plans.map MBQCCopyPlan.shape) = mode ++ shape.modes ++ tail := by
    conv_lhs => rw [hSplit]
    simp only [rspCopyModes,List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons,
      mode,tail,shape,List.append_assoc]
  have hLen : mode.length = mbqcPlanVertices pre := rspCopyModes_planLength pre
  have hMode := sourceMode_at shape r.isLt c.isLt
  have hLocal := (List.getElem?_eq_some_iff.mp hMode).1
  change (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
      (mbqcPlanVertices pre+c.val*shape.rows+r.val) .computational = _
  rw [List.getD_eq_getElem?_getD,hModes,List.append_assoc,
    List.getElem?_append_right (by rw [hLen]; omega),hLen,
    show mbqcPlanVertices pre+c.val*shape.rows+r.val-mbqcPlanVertices pre = c.val*shape.rows+r.val by omega,
    List.getElem?_append_left hLocal,hMode]
  rfl

variable {r : ℕ} [NeZero r]

/-- The ideal routed computation input uses the correct real/trap
plaintext at each site. Only the literal replayed pad remains on it. -/
theorem rspMBQCPaddedInput_modes (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r*r) (mode : Fin m → RSPComputationMode) (tape : Str)
    (hModes : ∀ i : Fin m, ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 = (mode i).axis choice) :
    rspMBQCPaddedInput log m tape = fun x => ∏ i : Fin m,
      let key := (rspMBQCKeyList log m tape).getD i.val (0,0)
      (padXT key.1 key.2 *ᵥ (mode i).plain) (x i) := by
  funext x
  unfold rspMBQCPaddedInput
  apply Finset.prod_congr rfl
  intro i _
  let record := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
  have hLabel : (log.retained.reverse.map rspComputationLabel).getD i.val (.computational false) =
      computationSiteLabel (record.axes 0) (record.label 0) := by
    have hi : i.val < log.retained.length := i.isLt.trans_le (hM.trans hKeep)
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_reverse,List.length_map] using hi), List.getElem_map,
      computationSiteLabel_record]
    simp only [record,keptAtTagVertex, Equiv.apply_symm_apply, Fin.val_castLE]
    rfl
  obtain ⟨j,hj⟩ := hModes i
  change record.axes 0 = (mode i).axis j at hj
  simp only [hLabel,hj,computationSiteLabel_axis_plain]

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeDefectOperators


set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 80000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- The physical branch accepts the good preparation projection or its
complement while retaining the same decoded answer and first-response record. -/
noncomputable def nativeDefectSideOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (good : Bool) (r : SourceRecord S κ L first) : Matrix (RetainedBasis n) (Qubits n) ℂ :=
  let P := sourceExtractionProjector axes (preparationBits (oldSourceLabel S κ L first axes decode r)) (RetainedMemory n)
  (if good then P else 1 - P) * retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r

private theorem cvqcPrivate9_binaryProjectorKrausFamily {A B I : Type*} [Fintype I] [Fintype B]
    [DecidableEq A] [DecidableEq B] (K : I → Matrix B A ℂ) (P : I → Matrix B B ℂ)
    (hK : IsKrausFamily K) (hP : ∀ r, (P r)ᴴ = P r) (hP₂ : ∀ r, P r * P r = P r) :
    IsKrausFamily (fun p : I × Bool => (if p.2 then P p.1 else 1 - P p.1) * K p.1) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type, ← hK]
  apply Finset.sum_congr rfl
  intro r _
  let D := P r
  have hD : Dᴴ = D := hP r
  have hD₂ : D * D = D := hP₂ r
  have hC : (1 - D) * (1 - D) = 1 - D := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hD₂, sub_self, sub_zero]
  rw [Fintype.sum_bool]
  change (D * K r)ᴴ * (D * K r) + ((1 - D) * K r)ᴴ * ((1 - D) * K r) = (K r)ᴴ * K r
  calc
    _ = (K r)ᴴ * (D * D + (1 - D) * (1 - D)) * K r := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hD,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hC, hD₂, add_sub_cancel, Matrix.mul_one]

/-- The two native G/B records resolve the unrestricted first-response Kraus
mass, so reading the marker implements a complete binary instrument. -/
theorem nativeDefectSideOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) :
    IsKrausFamily (fun p : SourceRecord S κ L first × Bool =>
      nativeDefectSideOperator S κ L first next anchor axes decode p.2 p.1) := by
  let K := retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes)
  let P (r : SourceRecord S κ L first) :=
    sourceExtractionProjector axes (preparationBits (oldSourceLabel S κ L first axes decode r)) (RetainedMemory n)
  classical
  exact cvqcPrivate9_binaryProjectorKrausFamily K P (retainedRecordOperator_krausFamily S κ L first next anchor _)
    (fun r => sourceExtractionProjector_hermitian axes _ _) (fun r => sourceExtractionProjector_idempotent axes _ _)

theorem nativeDefectSideOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (r : SourceRecord S κ L first) :
    nativeDefectSideOperator S κ L first next anchor axes decode good r *ᵥ runLayered prep (zeroState n) =
      fun p => nativeDefectSide S κ L first next prep anchor axes decode good r ((retainedLayoutBasis n).symm p) := by
  let lab := oldSourceLabel S κ L first axes decode r
  let u := sourceSignedRecord S κ L first next prep anchor axes r
  let P := sourceExtractionProjector axes (preparationBits lab) (RetainedMemory n)
  have hMap (t : MinusBasis 9 (Qubits n) → ℂ) :
      (fun p => retainedSignedDataChart n t ((retainedLayoutBasis n).symm p)) = retainedLayoutState n t := rfl
  have hGood : (fun p => retainedSourceRecord S κ L first next prep anchor axes decode true r
      ((retainedLayoutBasis n).symm p)) = P *ᵥ retainedLayoutState n u := by
    simp only [retainedSourceRecord, if_true]
    rw [hMap]
    exact retainedLayoutState_projector axes lab u
  have hReal : (fun p => retainedSourceRecord S κ L first next prep anchor axes decode false r
      ((retainedLayoutBasis n).symm p)) = retainedLayoutState n u := rfl
  rw [nativeDefectSideOperator, ← Matrix.mulVec_mulVec, retainedRecordOperator_mulVec]
  change (if good then P else 1 - P) *ᵥ retainedLayoutState n u = _
  cases good
  · simp only [Bool.false_eq_true, if_false, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [← hGood, ← hReal]
    rfl
  · rw [if_pos rfl, ← hGood]
    rfl

/-- The fixed-input marker is the actual native circuit, on any incoming
amplitude vector and with the entire adaptive first-response record retained. -/
theorem nativeDefectSideOperator_physical {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (good : Bool) (r : SourceRecord S κ L first) (input : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    let ψ := retainedSignedDataChart n u
    let C := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    (fun p => let x := (retainedLayoutBasis n).symm p
      if x (retainedDefectWire n) then 0
      else runLayered C ψ (Function.update x (retainedDefectWire n) good)) =
      nativeDefectSideOperator S κ L first next anchor axes decode good r *ᵥ input := by
  dsimp only
  rw [retainedDefectCircuit_projector]
  · rw [nativeDefectSideOperator, ← Matrix.mulVec_mulVec, retainedRecordOperator_mulVec]
    rfl
  · exact retainedSignedDataChart_clean _

private noncomputable def cvqcPrivate9_crossOperatorMap {A B : Type*} [Fintype A] (L R : Matrix B A ℂ) :
    Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun X := L * X * Rᴴ
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Each preparation-error pair defines a linear branch on arbitrary
incoming density operators, with its original decoded answer kept. -/
noncomputable def nativeDefectPairOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (pair : Fin 3) : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] RetainedLabelBlocks n :=
  LinearMap.pi fun v => ∑ r : SourceRecord S κ L first,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      cvqcPrivate9_crossOperatorMap (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
        (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r)
    else 0

/-- The real preparation filtered on the good native marker while retaining
the old answer and its original unnormalized branch probability. -/
noncomputable def nativeGoodSourceBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) : Superop (Qubits n) (RetainedBasis n) :=
  krausApply fun r : SourceRecord S κ L first =>
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      nativeDefectSideOperator S κ L first next anchor axes decode true r else 0

private theorem cvqcPrivate9_cross_real_sub_good {A B : Type*} [Fintype A] (K G D : Matrix B A ℂ)
    (ρ : Matrix A A ℂ) (h : K = G + D) :
    K * ρ * Kᴴ - G * ρ * Gᴴ = G * ρ * Dᴴ + D * ρ * Gᴴ + D * ρ * Dᴴ := by
  rw [h]
  simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- The actual source difference at the original label is exactly the three
common-record cross terms on every operator, including entangled inputs. -/
theorem nativeDefectPairOperator_sum {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    nativeRealSourceBranch S κ L first next anchor axes decode v ρ -
        nativeGoodSourceBranch S κ L first next anchor axes decode v ρ =
      ∑ pair : Fin 3, nativeDefectPairOperator S κ L first next anchor axes decode pair ρ v := by
  simp only [nativeRealSourceBranch, nativeGoodSourceBranch, krausApply, Fin.sum_univ_three,
    nativeDefectPairOperator, LinearMap.pi_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : v = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [nativeRealBranchOperator, if_pos h, cvqcPrivate9_crossOperatorMap, LinearMap.coe_mk, AddHom.coe_mk]
    let K := retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
    let G := nativeDefectSideOperator S κ L first next anchor axes decode true r
    let D := nativeDefectSideOperator S κ L first next anchor axes decode false r
    have hh : K = G + D := by
      simp only [K, G, D, nativeDefectSideOperator, if_true, Bool.false_eq_true, if_false,
        Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    exact cvqcPrivate9_cross_real_sub_good K G D ρ hh
  · simp only [nativeRealBranchOperator, if_neg h, Matrix.zero_mul, sub_self, LinearMap.zero_apply, add_zero]

theorem nativeDefectPairOperator_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (pair : Fin 3) :
    let ψ := runLayered prep (zeroState n)
    nativeDefectPairOperator S κ L first next anchor axes decode pair (Matrix.vecMulVec ψ (star ψ)) =
      nativeLabelledDefectPair S κ L first next prep anchor axes decode pair := by
  dsimp only
  funext v
  simp only [nativeDefectPairOperator, LinearMap.pi_apply, LinearMap.sum_apply, nativeLabelledDefectPair]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : v = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [if_pos h, cvqcPrivate9_crossOperatorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.star_mulVec, nativeDefectSideOperator_mulVec]
    ext x y
    rfl
  · simp only [if_neg h, LinearMap.zero_apply]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestSourceCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme}
variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

omit [NeZero r] in
/-- Counter concentration loses the same additive error for each retained
output event, with its own ideal probability. -/
theorem honestSourceEventCompleteness_of_lower (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hWin : (22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits+120) (d.localStep 0) (d.localStep 1)
      (zeroState d.attempt.n) (sourceFirstDecoder sourceCircuit.code) ≤ ε + ((2 : ℝ)^bits)⁻¹)
    (T : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) → ℝ)
    (ideal : ℝ) (hIdeal : ideal ≤ 1)
    (hLower : (ideal - (r*r : ℕ)*ε) * rspFairAverage (fun tape : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code) (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) (d.prover A) (2*d.attempts) (some [true])) ≤ rspFairAverage T) :
    ideal - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      d.attempts*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤ rspFairAverage T := by
  let N := d.attempts
  let W := rspAttemptCoinWidth S κ L bits
  let P := d.prover A
  let check := rspAttemptChecks C₀ depth modes.length
  let decode := sourceFirstDecoder sourceCircuit.code
  let F (tape : Qubits (N*W)) := runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape) check)
    P (2*N) (some [true])
  let G (tape : Qubits (N*W)) := runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape) (fun log => !(check log)))
    P (2*N) (some [true])
  let γ := ideal - (r*r : ℕ)*ε
  let error := ε + ((2 : ℝ)^bits)⁻¹
  have hError : 0 ≤ error := add_nonneg hε (by positivity)
  have hTagLower : γ * rspFairAverage F ≤ rspFairAverage T := hLower
  have hFail := d.fairTape_counter_rejection_le A S κ L bits C₀ depth modes decode hN hC₀ hd hdK error hError hWin
  have hComplement (tape : Qubits (N * W)) : F tape + G tape = 1 :=
    rspPrefixTapeParty_complement S κ L bits C₀ depth r modes decode (List.ofFn tape) P (2 * N) (by rw [show N = _ from hN]) check
  have hTotal := congrArg rspFairAverage (funext hComplement)
  rw [rspFairAverage_add F G, rspFairAverage_const] at hTotal
  have hGF : 0 ≤ rspFairAverage G := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => runFrom_nonneg _ _ _ _ _ _ _)
  have hCross : 0 ≤ (1 - ideal + (r * r : ℕ) * ε) * rspFairAverage G :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr hIdeal) (mul_nonneg (by positivity) hε)) hGF
  have hDirect : ideal - rspFairAverage G - (r * r : ℕ) * ε ≤ rspFairAverage T := by
    have hF : rspFairAverage F = 1 - rspFairAverage G := by linarith only [hTotal]
    have hScaled : γ * rspFairAverage F =
        ideal - rspFairAverage G - (r * r : ℕ) * ε +
          (1 - ideal + (r * r : ℕ) * ε) * rspFairAverage G := by
      rw [hF]
      unfold γ
      ring
    rw [hScaled] at hTagLower
    linarith only [hTagLower, hCross]
  change _ ≤ rspFairAverage T
  have hTail : rspFairAverage G ≤
      Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
        N * (((2 : ℝ) ^ bits)⁻¹ + error) := hFail
  have hErrors : ((2 : ℝ) ^ bits)⁻¹ + error = ε + 2 * ((2 : ℝ) ^ bits)⁻¹ := by
    unfold error
    ring
  rw [hErrors] at hTail
  linarith only [hTail, hDirect]

omit [NeZero r] in
/-- The full acceptance event has ideal probability one. -/
theorem honestSourceCompleteness_of_lower (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hWin : (22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits+120) (d.localStep 0) (d.localStep 1)
      (zeroState d.attempt.n) (sourceFirstDecoder sourceCircuit.code) ≤ ε + ((2 : ℝ)^bits)⁻¹)
    (T : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) → ℝ)
    (hLower : (1 - (r*r : ℕ)*ε) * rspFairAverage (fun tape : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code) (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) (d.prover A) (2*d.attempts) (some [true])) ≤ rspFairAverage T) :
    1 - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      d.attempts*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤ rspFairAverage T :=
  honestSourceEventCompleteness_of_lower A d S κ L bits C₀ depth modes hN hC₀ hd hdK ε hε hWin T 1 le_rfl hLower

theorem honestSourceTagCompleteness_of_effect (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r * r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : tag.BellEffectCorrect M.toTM2ComputableAux (rspAttemptCount C₀ modes.length depth))
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    let P := d.prover M.toTM2ComputableAux
    let W := rspAttemptCoinWidth S κ L bits
    1 - (Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
      N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε) ≤
      rspFairAverage (fun tape : Qubits (N * W) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
          (List.ofFn tape)) P (2 * N + 1) (some [true])) := by
  let N := rspAttemptCount C₀ modes.length depth
  let B₀ := B.toTM2ComputableAux
  let src := (sourcePublic packetSize data gates reports hFit).bounds B
  let A := M.toTM2ComputableAux
  let hK : 11 ≤ src.source.k := by exact le_rfl
  let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap hK hStride hBase hData
  let P := d.prover A
  let ref : Fin 11 ↪ Fin d.attempt.n := attachedReference B₀ src questionCap
  let W := rspAttemptCoinWidth S κ L bits
  let check := rspAttemptChecks C₀ depth modes.length
  let decode := sourceFirstDecoder sourceCircuit.code
  let F (tape : Qubits (N * W)) := runParty
    (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape) check) P (2 * N) (some [true])
  let T (tape : Qubits (N * W)) := runParty
    (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])
  let γ := 1 - (r * r : ℕ) * ε
  have hCal := rspCalibrationNumerator_pos C₀ modes.length depth hC₀ hd hdK
  have hRef : d.reference = nineReference ref := by
    apply Function.Embedding.ext
    intro j
    rfl
  have hPrep := sourceAttemptPreparation_draw (S := S) (κ := κ) (L := L) (bits := bits) B₀
    tag N src questionCap hK hStride hBase hData C₀ depth modes
  have hPass (setup : Fin N → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L) :
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o := by
    apply d.retained_tag_unscale C₀ depth modes setup hKeep o ref hRef (hPrep setup hKeep) γ
    exact rspRetainedPreparationExperiment_lower B κ L packetSize data gates reports hFit hPackets hCompiler σ ε hCorrect
      hDepth hSize _
  have hTagLower : γ * rspFairAverage F ≤ rspFairAverage T :=
    d.fairTape_tag_acceptance_lower_of_effect M C₀ depth modes hTag rfl hGrid hCal γ hPrep hPass
  have hScores := honestSampledCliffordScore_ge B κ L bits packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize
  let error := ε + ((2 : ℝ) ^ bits)⁻¹
  have hWin : (22 + Real.sqrt 2) / 24 -
      sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode ≤ error := by
    have h := hScores
    dsimp only at h
    have hNew : (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
        sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode := h
    unfold error
    linarith only [hNew]
  exact honestSourceCompleteness_of_lower A d S κ L bits C₀ depth modes rfl hC₀ hd hdK ε hε hWin T hTagLower

/-- The checked honest source pair and original adaptive tag step pass the
literal finite-coin verifier, up to the source concentration, QFHE and
dyadic sampling errors. -/
theorem honestSourceTagCompleteness (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports stride : ℕ) (hFit : 11 ≤ data)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ stride)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r * r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : SourceTagCompilerCorrect tagFn)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let tag := rspTagBounds M r N stride (src.pipeline.width B₀)
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride rfl (by exact le_rfl)
    let P := d.prover M.toTM2ComputableAux
    let W := rspAttemptCoinWidth S κ L bits
    1 - (Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
      N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε) ≤
      rspFairAverage (fun tape : Qubits (N * W) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
          (List.ofFn tape)) P (2 * N + 1) (some [true])) := by
  let N := rspAttemptCount C₀ modes.length depth
  let tag := rspTagBounds M r N stride
    (((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
  exact honestSourceTagCompleteness_of_effect B M κ L bits C₀ depth modes packetSize data gates reports hFit tag
    hStride rfl (Nat.le_refl _) hC₀ hd hdK hGrid hPackets hCompiler (tag.bellEffectCorrect M N hTag rfl)
    σ ε hε hCorrect hDepth hSize

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSourceChronology


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 180000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder

private theorem cvqcPrivate11_outputReindex_gram {A B C : Type*} [Fintype B] [Fintype C]
    (M : Matrix B A ℂ) (e : C ≃ B) : (M.submatrix e id)ᴴ * M.submatrix e id = Mᴴ * M := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private noncomputable def cvqcPrivate11_reindexSourceOutput {A B C I : Type*} [Fintype B] [Fintype C] [Fintype I]
    [DecidableEq A] (e : C ≃ B) (M : SourceBranchInstrument A B I) : SourceBranchInstrument A C I where
  op r := (M.op r).submatrix e id
  gram_le := by simpa only [cvqcPrivate11_outputReindex_gram] using M.gram_le

/-- The retained request and branch selection at a specific point in the
chronological experiment. A strategy can choose it from the preceding record. -/
structure NativeSourceChoice where
  ideal : Bool
  anchor : Fin 9
  axes : Fin 9 → Axis
  reference : Question 9
  decode : RSPFirstDecoder

/-- The complete native source call, retaining all private answer bits and
incoherent first-response records on the physical computational-basis layout. -/
noncomputable def nativeCompleteSourceCall {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) :
    SourceBranchInstrument (Qubits n) (Qubits (regularTagWidth n)) (Qubits 9 × NativePreparationRecord S κ L first) :=
  cvqcPrivate11_reindexSourceOutput (retainedLayoutBasis n) ⟨(fun p => nativePreparationOperator S κ L first next choose.anchor
    choose.axes choose.reference choose.decode choose.ideal p.1 p.2),
    (nativePreparationOperator_krausFamily S κ L first next choose.anchor choose.axes choose.reference
      choose.decode choose.ideal).le⟩

theorem nativeCompleteSourceCall_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) :
    IsKrausFamily (nativeCompleteSourceCall S κ L first next choose).op := by
  unfold IsKrausFamily nativeCompleteSourceCall cvqcPrivate11_reindexSourceOutput
  simp only [cvqcPrivate11_outputReindex_gram]
  exact nativePreparationOperator_krausFamily S κ L first next choose.anchor choose.axes choose.reference
    choose.decode choose.ideal

/-- Allocating the extracted data, flag and work registers of a native call
produces the physical memory on which the next packet acts. -/
abbrev nativeSourceWidth (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => regularTagWidth (nativeSourceWidth n i)

/-- The coherent packet operators refine the actual raw sequence by all
nine private answers and all records of the chosen real or ideal source. -/
abbrev NativeSourceHistory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) : ℕ → Type
  | 0 => Unit
  | i + 1 => NativeSourceHistory S κ L first i × (Qubits 9 × NativePreparationRecord S κ L (first i))

noncomputable instance nativeSourceHistoryFintype {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) :
    (i : ℕ) → Fintype (NativeSourceHistory S κ L first i)
  | 0 => inferInstanceAs (Fintype Unit)
  | i + 1 =>
    @instFintypeProd (NativeSourceHistory S κ L first i) (Qubits 9 × NativePreparationRecord S κ L (first i))
      (nativeSourceHistoryFintype S κ L first i) inferInstance

/-- The literal chronological product of the chosen native source call
operators. Each new physical packet sees the preceding survivor register. -/
noncomputable def nativeSourceChronology {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice) :
    (i : ℕ) → SourceBranchInstrument (Qubits n) (Qubits (nativeSourceWidth n i)) (NativeSourceHistory S κ L first i)
  | 0 => by
    change SourceBranchInstrument (Qubits n) (Qubits n) Unit
    exact ⟨fun _ => 1, by simp only [Matrix.conjTranspose_one, Matrix.one_mul, Fintype.sum_unique, le_refl]⟩
  | i + 1 => (nativeSourceChronology S κ L first next choose i).thenBranch fun h =>
      nativeCompleteSourceCall S κ L (first i) (next i) (choose i h)

/-- The retained mixed output is the exactly conditioned chronological
composition with the next request selected from the previous real record. -/
theorem nativeSourceChronology_succ_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice)
    (i : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let previous := nativeSourceChronology S κ L first next choose i
    krausApply (nativeSourceChronology S κ L first next choose (i + 1)).op ρ =
      ∑ h : NativeSourceHistory S κ L first i,
        krausApply (nativeCompleteSourceCall S κ L (first i) (next i) (choose i h)).op
          (previous.op h * ρ * (previous.op h)ᴴ) :=
  SourceBranchInstrument.thenBranch_apply (nativeSourceChronology S κ L first next choose i) _ ρ

private theorem cvqcPrivate11_thenBranch_normalized {A B C R U : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype R] [Fintype U] [DecidableEq A] [DecidableEq B]
    (K : SourceBranchInstrument A B R) (L' : R → SourceBranchInstrument B C U)
    (hK : IsKrausFamily K.op) (hL : ∀ r, IsKrausFamily (L' r).op) :
    IsKrausFamily (K.thenBranch L').op := by
  unfold IsKrausFamily at hK hL ⊢
  rw [Fintype.sum_prod_type, ← hK]
  apply Finset.sum_congr rfl
  intro r _
  let T := K.op r
  let D u := (L' r).op u
  change (∑ u, (D u * T)ᴴ * (D u * T)) = Tᴴ * T
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc (D _)ᴴ (D _) T]
  rw [← Matrix.sum_mul]
  have h : ∑ u, (D u)ᴴ * D u = 1 := hL r
  rw [h, Matrix.one_mul]

/-- Every chronological answer trajectory contributes its actual trace, and
retaining all trajectories preserves the incoming trace, for every strategy. -/
theorem nativeSourceChronology_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice)
    (i : ℕ) : IsKrausFamily (nativeSourceChronology S κ L first next choose i).op := by
  induction i with
  | zero =>
    change (∑ _ : Unit, (1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * 1) = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Fintype.sum_unique]
  | succ i ih =>
    exact cvqcPrivate11_thenBranch_normalized (nativeSourceChronology S κ L first next choose i) _ ih
      (fun h => nativeCompleteSourceCall_krausFamily S κ L _ _ (choose i h))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRawGoodOperator


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli NativeFiniteChoice
open scoped Matrix

/-- Express the actual good retained operator in the original native
coordinates, keeping the complete first-response record fixed. -/
noncomputable def nativeSourceRawGoodOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) : Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ :=
  (nativeDefectSideOperator S κ L first next anchor axes decode true r).submatrix (retainedLayoutBasis n) id

/-- On any original incoming amplitude, the rectangular retained
operator is the actual native good projection for that same record. -/
theorem nativeSourceRawGoodOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    nativeSourceRawGoodOperator S κ L first next anchor axes decode r *ᵥ input =
      retainedSignedDataChart n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ u) := by
  intro lab q u
  have hState :
      nativeDefectSideOperator S κ L first next anchor axes decode true r *ᵥ input =
        retainedLayoutState n (canonicalPreparationProjector (Qubits n) axes lab *ᵥ u) := by
    rw [nativeDefectSideOperator, ← Matrix.mulVec_mulVec, retainedRecordOperator_mulVec]
    simp only [if_true]
    exact (retainedLayoutState_projector axes lab u).symm
  funext x
  have h := congrFun hState (retainedLayoutBasis n x)
  change _ = retainedSignedDataChart n
    (canonicalPreparationProjector (Qubits n) axes lab *ᵥ u) ((retainedLayoutBasis n).symm (retainedLayoutBasis n x)) at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The actual forced-source twirl fixes the good branch for every
incoming operator, even after conditioning on one fixed original
ciphertext and raw reply. -/
theorem nativeSourceRawGood_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (i : Fin 19) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    let G := nativeSourceRawGoodOperator S κ L first next anchor axes decode r
    sourceTwirlTerm (nativeTwirlGenerator n) i.val (G * ρ * Gᴴ) = 0 := by
  intro G
  let U := (nativeCircuitLinear (nativeSourceTwirlWord n i)).toMatrix'
  let lab := oldSourceLabel S κ L first axes decode r
  let c := answerSign (preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab)
  have hState (x : QState n) : runLayered (nativeSourceTwirlWord n i) (G *ᵥ x) = c • (G *ᵥ x) := by
    rw [nativeSourceRawGoodOperator_mulVec]
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q x r
    let v := canonicalPreparationProjector (Qubits n) axes lab *ᵥ u
    change runLayered (nativeSourceTwirlWord n i) (retainedSignedDataChart n v) = c • retainedSignedDataChart n v
    rw [← retainedSignedDataChart_twirlWord]
    unfold v
    rw [Matrix.mulVec_mulVec,sourceTwirl_goodProjector_eigen i axes lab hAxis,Matrix.smul_mulVec,map_smul]
  have hUG : U * G = c • G := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
    change (nativeCircuitLinear (nativeSourceTwirlWord n i)).toMatrix' *ᵥ (G *ᵥ x) = _
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeCircuitLinear_apply,hState]
  have hc : c * star c = 1 := by
    unfold c
    cases preparationReportedParity (coordinateMask (sourceTwirlCoordinate i).2) lab <;> simp [answerSign]
  have hFixed : nativeTwirlGenerator n i.val (G * ρ * Gᴴ) = G * ρ * Gᴴ := by
    have hWord : nativeTwirlGenerator n i.val = nativeWordChannel (nativeSourceTwirlWord n i) := by
      change nativeWordChannel (if h : i.val < 19 then nativeSourceTwirlWord n ⟨i.val,h⟩ else []) = _
      rw [dif_pos i.isLt]
    rw [hWord]
    change U * (G*ρ*Gᴴ) * Uᴴ = _
    rw [show U * (G*ρ*Gᴴ) * Uᴴ = (U*G)*ρ*(U*G)ᴴ by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc],hUG]
    simp only [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,smul_smul,mul_comm (star c) c,hc,one_smul]
  simp only [sourceTwirlTerm,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,hFixed,sub_self,smul_zero]

private theorem cvqcPrivate12_nativeSourceRawGood_zero_row {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (x : Qubits (regularTagWidth n)) (y : Qubits n)
    (j : Fin regularTagCount) (hx : x (cleanWire (n+1) regularTagCount j) = true) :
    nativeSourceRawGoodOperator S κ L first next anchor axes decode r x y = 0 := by
  have h := nativeSourceRawGoodOperator_mulVec S κ L first next anchor axes decode r (Pi.single y 1)
  dsimp only at h
  rw [Matrix.mulVec_single_one] at h
  change (nativeSourceRawGoodOperator S κ L first next anchor axes decode r).col y x = 0
  rw [h]
  exact retainedSignedDataChart_clean _ x j hx

/-- The exact native good density is clean on both axes of the original
register. This holds on arbitrary signed incoming operators. -/
theorem nativeSourceRawGood_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let G := nativeSourceRawGoodOperator S κ L first next anchor axes decode r
    RetainedCleanDensity (G * ρ * Gᴴ) := by
  intro G x y j h
  rcases h with hx | hy
  · have hG (a : Qubits n) : G x a = 0 := cvqcPrivate12_nativeSourceRawGood_zero_row S κ L first next anchor axes decode r x a j hx
    simp only [Matrix.mul_apply,hG,zero_mul,Finset.sum_const_zero]
  · have hG (a : Qubits n) : G y a = 0 := cvqcPrivate12_nativeSourceRawGood_zero_row S κ L first next anchor axes decode r y a j hy
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hG,star_zero,mul_zero,Finset.sum_const_zero]

/-- Reconstructing the native good source branch returns its exact
original private decoded label, even on arbitrary incoming operators
and before any public raw-report conditioning has been forgotten. -/
theorem nativeSourceRawGood_reconstructed {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    let G := nativeSourceRawGoodOperator S κ L first next anchor axes decode r
    let M := nativeDefectSideOperator S κ L first next anchor axes decode true r
    let label := preparationBits (oldSourceLabel S κ L first axes decode r)
    measureRetainedLabel n axes (G * ρ * Gᴴ) v = if v = label then M * ρ * Mᴴ else 0 := by
  intro G M label
  change retainedAnswerBlock v (classicalReconstruction axes (G*ρ*Gᴴ)) = _
  rw [classicalReconstruction_branch axes v _ (nativeSourceRawGood_clean S κ L first next anchor axes decode r ρ)]
  have hDensity : retainedLayoutMatrix (G*ρ*Gᴴ) = M*ρ*Mᴴ := by
    let e := retainedLayoutBasis n
    change (G*ρ*Gᴴ).submatrix e.symm e.symm = _
    unfold G nativeSourceRawGoodOperator
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
    have hM : (M.submatrix e id).submatrix e.symm id = M := by
      ext x y
      simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
    have hMt : (Mᴴ.submatrix id e).submatrix id e.symm = Mᴴ := by
      ext x y
      simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
    change (M.submatrix e id).submatrix e.symm id * ρ * (Mᴴ.submatrix id e).submatrix id e.symm = _
    rw [hM,hMt]
  rw [hDensity]
  let P := sourceExtractionProjector axes v (RetainedMemory n)
  have hP : Pᴴ = P := sourceExtractionProjector_hermitian axes v _
  have hM : P*M = if v = label then M else 0 := by
    have hM : M = sourceExtractionProjector axes label (RetainedMemory n) *
        retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r := rfl
    rw [hM,← Matrix.mul_assoc,show P = sourceExtractionProjector axes v (RetainedMemory n) from rfl,
      sourceProjector_orthogonal]
    by_cases hv : v = label <;> simp [hv]
  change P * (M*ρ*Mᴴ) * P = _
  rw [show P*(M*ρ*Mᴴ)*P = (P*M)*ρ*(P*M)ᴴ by
    rw [Matrix.conjTranspose_mul,hP]; simp only [Matrix.mul_assoc],hM]
  by_cases h : v = label <;> simp [h]


end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPClassicalExecution


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate13_zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

private def cvqcPrivate13_deterministicParty (next : Transcript → Str) (out : Transcript → Option Str) : ClassicalParty :=
  ⟨fun _ => 0, fun tr _ => next tr, out⟩

private theorem cvqcPrivate13_deterministic_runFrom (P : Prover) (next : Transcript → Str) (out : Transcript → Option Str)
    (z : Option Str) (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (cvqcPrivate13_deterministicParty next out) P z i (k + 1) tr ψ =
      match P.steps[i]? with
      | none => runFrom (cvqcPrivate13_deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (cvqcPrivate13_deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ))) := by
  let result :=
    match P.steps[i]? with
    | none => runFrom (cvqcPrivate13_deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, [])]) ψ
    | some s => ∑ a : Qubits s.outW.length,
        runFrom (cvqcPrivate13_deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, List.ofFn a)])
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))
  change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, result) = result
  simp only [pow_zero, inv_one, one_mul, cvqcPrivate13_zero_coin_sum]

/-- With enough message capacity for the specified interaction, the classical
verifier's literal rejection probability is the Boolean experiment's false
mass. The verifier still clips both directions in its own view. -/
theorem runFrom_verifier_reject_eq (V : ClassicalVerifier) (input tape : Str) (P : Prover)
    (next : List Str → Str) (accept : List Str → Bool)
    (hNext : ∀ tr : Transcript, V.next (V.view input tape tr) =
      next (tr.map fun p => p.2.take (V.msgBound input)))
    (hAccept : ∀ tr : Transcript, (V.output (V.view input tape tr)).isSome =
      accept (tr.map fun p => p.2.take (V.msgBound input)))
    (hMessage : ∀ raw : List Str, (next raw).length ≤ V.msgBound input)
    (hReport : ∀ s ∈ P.steps, s.outW.length ≤ V.msgBound input)
    (i k : ℕ) (tr : Transcript) (hTrace : ∀ p ∈ tr, p.2.length ≤ V.msgBound input) (ψ : QState P.n) :
    runFrom (V.party input tape) P none i k tr ψ =
      runFrom (party (fun tr => next (tr.map Prod.snd)) (fun tr => accept (tr.map Prod.snd)))
        P (some [false]) i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero =>
    have hRaw : (tr.map fun p => p.2.take (V.msgBound input)) = tr.map Prod.snd :=
      List.map_congr_left fun p hp => List.take_of_length_le (hTrace p hp)
    have h := hAccept tr
    rw [hRaw] at h
    cases ho : V.output (V.view input tape tr) with
    | none =>
      have hb : accept (tr.map Prod.snd) = false := by simpa only [ho, Option.isSome_none] using h.symm
      simp [runFrom, ClassicalVerifier.party, party, ho, hb]
    | some z =>
      have hb : accept (tr.map Prod.snd) = true := by simpa only [ho, Option.isSome_some] using h.symm
      simp [runFrom, ClassicalVerifier.party, party, ho, hb]
  | succ k ih =>
    have hRaw : (tr.map fun p => p.2.take (V.msgBound input)) = tr.map Prod.snd :=
      List.map_congr_left fun p hp => List.take_of_length_le (hTrace p hp)
    have hm : (V.next (V.view input tape tr)).take (V.msgBound input) = next (tr.map Prod.snd) := by
      rw [hNext, hRaw]
      exact List.take_of_length_le (hMessage _)
    have hExtend (w : Str) (hw : w.length ≤ V.msgBound input) :
        ∀ p ∈ tr ++ [(next (tr.map Prod.snd), w)], p.2.length ≤ V.msgBound input := by
      intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hTrace p hp
      · exact hw
    rw [show V.party input tape = cvqcPrivate13_deterministicParty
        (fun tr => (V.next (V.view input tape tr)).take (V.msgBound input)) (fun tr => V.output (V.view input tape tr))
      from rfl, show party (fun tr => next (tr.map Prod.snd)) (fun tr => accept (tr.map Prod.snd)) =
        cvqcPrivate13_deterministicParty (fun tr => next (tr.map Prod.snd)) (fun tr => some [accept (tr.map Prod.snd)]) from rfl,
      cvqcPrivate13_deterministic_runFrom, cvqcPrivate13_deterministic_runFrom]
    simp only [hm]
    cases hs : P.steps[i]? with
    | none => exact ih _ _ (hExtend [] (Nat.zero_le _)) _
    | some s =>
      have hWidth := hReport s (List.mem_of_getElem? hs)
      exact Finset.sum_congr rfl fun a _ => ih _ _ (hExtend (List.ofFn a) (by simp [hWidth])) _

/-- A deterministic Boolean party's two output strings account for the
entire incoming Born mass, also for adaptive messages. -/
theorem boolean_runFrom_total (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i k tr ψ +
      runFrom (party next accept) P (some [false]) i k tr ψ = bornWeight ψ := by
  induction k generalizing i tr ψ with
  | zero => cases h : accept tr <;> simp [runFrom, party, bornWeight, h]
  | succ k ih =>
    rw [show party next accept = cvqcPrivate13_deterministicParty next (fun tr => some [accept tr]) from rfl,
      cvqcPrivate13_deterministic_runFrom, cvqcPrivate13_deterministic_runFrom]
    cases hs : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      rw [← Finset.sum_add_distrib]
      simp only [show ∀ (j : ℕ) (qs : Transcript) (φ : QState P.n),
        runFrom (cvqcPrivate13_deterministicParty next (fun tr => some [accept tr])) P (some [true]) j k qs φ +
          runFrom (cvqcPrivate13_deterministicParty next (fun tr => some [accept tr])) P (some [false]) j k qs φ =
          bornWeight φ from ih]
      rw [bornWeight_sum_project]
      exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open BoundedStackExecution Turing NativeFixedTranscript

private theorem cvqcPrivate13_rspRequest_first_fits {S : QFHEScheme} {κ L bits packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (log : RSPAttemptLog) (seed : RSPAttemptCoins S κ L bits) :
    (rspAttemptFirstPacket (rspAttemptRequest C₀ depth modes log seed) seed).length ≤ packetSize := by
  let q := (rspAttemptRequest C₀ depth modes log seed).first
  have hWidth : (q.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 := by
    dsimp only [q, rspAttemptRequest, rspAttemptRequestAtCount]
    split
    · exact sourcePrepare_code_length _
    · exact sourceTest_first_code_length _
  let x := q.fixedCode (Question.frameWidth 9)
  let k := S.gen κ L (List.ofFn seed.keygen)
  let coin : Qubits (S.encCoins κ x.length) := fun j =>
    seed.encrypt (Fin.cast (congrArg (S.encCoins κ) hWidth) j)
  have hCoin : List.ofFn coin = List.ofFn seed.encrypt := by
    unfold coin
    exact List.ofFn_congr (congrArg (S.encCoins κ) hWidth) _
  change (tup [k.2, S.enc κ k.1 x (List.ofFn seed.encrypt)]).length ≤ packetSize
  rw [← hCoin]
  exact (hPackets x hWidth seed.keygen coin).1

private theorem cvqcPrivate13_rspRequest_second_fits {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ depth : ℕ) (modes : List RSPComputationMode) (log : RSPAttemptLog)
    (seed : RSPAttemptCoins S κ L bits) :
    (rspAttemptRequest C₀ depth modes log seed).secondMessage.length ≤ questionCap := by
  unfold rspAttemptRequest rspAttemptRequestAtCount
  split
  · exact Nat.zero_le _
  · exact (sourceSecondQuestion_fits _).2

/-- Outgoing messages fit on every raw transcript, including histories an
arbitrary prover can submit. -/
theorem rspVerifierNext_fits {S : QFHEScheme} {κ L bits packetSize data gates reports C₀ depth r : ℕ}
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) :
    (rspVerifierNext S κ L bits C₀ depth r modes decode tape raw).length ≤
      rspHonestMessageCap r (rspAttemptCount C₀ modes.length depth) packetSize reports := by
  unfold rspVerifierNext
  dsimp only
  split
  · split
    · exact (cvqcPrivate13_rspRequest_first_fits hPackets C₀ depth modes _ _).trans (by unfold rspHonestMessageCap; omega)
    · exact (cvqcPrivate13_rspRequest_second_fits C₀ depth modes _ _).trans (by unfold rspHonestMessageCap; omega)
  · split
    · rename_i hRound
      have hCount := rspVerifierPrefixLog_count S κ L bits C₀ depth modes decode tape raw
      rw [hRound.1, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hCount
      have hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ depth modes decode tape raw
      have hTag := rspVerifierTagMessage_length_le r _ hHistory.1 hHistory.2
      rw [hCount] at hTag
      unfold rspHonestMessageCap
      omega
    · exact Nat.zero_le _

section ReportWidths

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {r : ℕ} (A B : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)] [∀ k, Fintype (B.tm.Γ k)]

/-- The capacity controls the complete measured words, including padding and
blank preparation replies. -/
theorem sourceSchedule_report_fits (tag : TagRoundBounds r) (attempts : ℕ)
    (source : RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B) (hData : attempts * tag.stride ≤ tag.pipeline.data)
    (packetSize : ℕ) :
    let d := HonestRSPSchedule.fromSource B tag attempts source capacity hK hStride hBase hData
    ∀ s ∈ (d.prover A).steps,
      s.outW.length ≤ rspHonestMessageCap r attempts packetSize source.pipeline.reports := by
  dsimp only
  let d := HonestRSPSchedule.fromSource B tag attempts source capacity hK hStride hBase hData
  change ∀ s ∈ d.sourceSteps A ++ [d.tag.step A],
    s.outW.length ≤ rspHonestMessageCap r attempts packetSize source.pipeline.reports
  intro s h
  rcases List.mem_append.mp h with hs | ht
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
    obtain ⟨s₀, hSource, rfl⟩ := List.mem_map.mp hi
    change s₀ ∈ [attachedFirst B source capacity, attachedSecond B source capacity hK] at hSource
    simp only [NativeRoundSerializer.relocateStep, List.length_map]
    rcases List.mem_cons.mp hSource with rfl | h₂
    · change ((source.firstStep B).outW.map (firstBank B source capacity)).length ≤
        rspHonestMessageCap r attempts packetSize source.pipeline.reports
      rw [List.length_map, source.reportWidth B]
      unfold rspHonestMessageCap
      omega
    · obtain rfl := List.mem_singleton.mp h₂
      change ((honestSecondStep capacity).outW.map (secondBank B source capacity hK)).length ≤
        rspHonestMessageCap r attempts packetSize source.pipeline.reports
      rw [List.length_map, honestSecondStep_report_width]
      unfold rspHonestMessageCap
      omega
  · obtain rfl := List.mem_singleton.mp ht
    rw [d.tag.step_reportLength A]
    unfold rspHonestMessageCap
    omega

end ReportWidths

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme} {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

set_option maxRecDepth 12000 in
/-- The actual PPT verifier on its source setup has the literal finite-tape
rejection bound against the checked honest schedule. -/
theorem honestSourceClassicalCompleteness_of_effect (hS : S.Efficient) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : modes.length = r * r)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : tag.BellEffectCorrect M.toTM2ComputableAux (rspAttemptCount C₀ modes.length depth))
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
      rspHonestMessageCap r N packetSize reports⟩
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    let P := d.prover M.toTM2ComputableAux
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.rounds p.encode = 2 * N + 1 ∧
      V.coinLen p.encode = N * rspAttemptCoinWidth S κ L bits ∧
      V.msgBound p.encode = p.messageCap ∧
      rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
        runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤
        Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
          N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε := by
  let N := rspAttemptCount C₀ modes.length depth
  let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
    rspHonestMessageCap r N packetSize reports⟩
  let B₀ := B.toTM2ComputableAux
  let src := (sourcePublic packetSize data gates reports hFit).bounds B
  let hK : 11 ≤ src.source.k := by exact le_rfl
  let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap hK hStride hBase hData
  let A := M.toTM2ComputableAux
  let P := d.prover A
  let W := rspAttemptCoinWidth S κ L bits
  let decode := sourceFirstDecoder sourceCircuit.code
  let error := Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
    N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε
  obtain ⟨V, hV, hSpec⟩ := uniformSourceVerifier hS
  have hValid : p.Valid := ⟨hC₀, hd, hdK, Nat.pos_of_ne_zero (NeZero.ne r), hGrid⟩
  obtain ⟨hRounds, hCoins, hCap, hView⟩ := hSpec p hValid
  dsimp only [p] at hView
  refine ⟨V, hV, hRounds, hCoins, hCap, ?_⟩
  change rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
    runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤ error
  rw [hRounds, hCoins]
  let pass (tape : Qubits (N * W)) := runParty
    (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])
  let reject (tape : Qubits (N * W)) := runParty (V.party p.encode (List.ofFn tape)) P (2 * N + 1) none
  have hPass : 1 - error ≤ rspFairAverage pass :=
    honestSourceTagCompleteness_of_effect B M κ L bits C₀ depth modes packetSize data gates reports hFit tag hStride hBase hData
      hC₀ hd hdK hGrid.ge hPackets hCompiler hTag σ ε hε hCorrect hDepth hSize
  have hTotal (seed : Qubits (N * W)) : pass seed + reject seed = 1 := by
    let tape := List.ofFn seed
    let next := rspVerifierNext S κ L bits C₀ depth r modes decode tape
    let accept := rspVerifierAccepted S κ L bits C₀ depth r modes decode tape
    have hNext (tr : Transcript) : V.next (V.view p.encode tape tr) =
        next (tr.map fun e => e.2.take (V.msgBound p.encode)) := by
      rw [hCap]
      exact (hView tape tr).1
    have hAccept (tr : Transcript) : (V.output (V.view p.encode tape tr)).isSome =
        accept (tr.map fun e => e.2.take (V.msgBound p.encode)) := by
      rw [hCap]
      exact (hView tape tr).2
    have hMessage (raw : List Str) : (next raw).length ≤ V.msgBound p.encode := by
      rw [hCap]
      exact rspVerifierNext_fits modes decode tape raw hPackets
    have hReport (s : RoundStep P.n) (hs : s ∈ P.steps) : s.outW.length ≤ V.msgBound p.encode := by
      rw [hCap]
      exact sourceSchedule_report_fits A B₀ tag N src questionCap hK hStride hBase hData packetSize s hs
    have hReject := runFrom_verifier_reject_eq V p.encode tape P next accept hNext hAccept hMessage hReport
      0 (2 * N + 1) [] (by simp) (zeroState P.n)
    change runFrom (party (fun tr => next (tr.map Prod.snd)) (fun tr => accept (tr.map Prod.snd)))
        P (some [true]) 0 (2 * N + 1) [] (zeroState P.n) +
      runFrom (V.party p.encode tape) P none 0 (2 * N + 1) [] (zeroState P.n) = 1
    rw [hReject, boolean_runFrom_total, bornWeight_zeroState]
  have hAverage := congrArg rspFairAverage (funext hTotal)
  rw [rspFairAverage_add pass reject, rspFairAverage_const] at hAverage
  change rspFairAverage reject ≤ error
  linarith only [hAverage, hPass]

theorem honestSourceClassicalCompleteness (hS : S.Efficient) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode)
    (packetSize data gates reports stride : ℕ) (hFit : 11 ≤ data)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ stride)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : modes.length = r * r)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : SourceTagCompilerCorrect tagFn)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
      rspHonestMessageCap r N packetSize reports⟩
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let tag := rspTagBounds M r N stride (src.pipeline.width B₀)
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride rfl (by exact le_rfl)
    let P := d.prover M.toTM2ComputableAux
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.rounds p.encode = 2 * N + 1 ∧
      V.coinLen p.encode = N * rspAttemptCoinWidth S κ L bits ∧
      V.msgBound p.encode = p.messageCap ∧
      rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
        runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤
        Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
          N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε := by
  let N := rspAttemptCount C₀ modes.length depth
  let tag := rspTagBounds M r N stride
    (((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
  exact honestSourceClassicalCompleteness_of_effect B M hS κ L bits C₀ depth modes packetSize data gates reports
    hFit tag hStride rfl (Nat.le_refl _) hC₀ hd hdK hGrid hPackets hCompiler (tag.bellEffectCorrect M N hTag rfl)
    σ ε hε hCorrect hDepth hSize

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCompactMBQCHandoff


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

/-- The physical scratch starts at the end of the complete routed source
core, immediately after all its spectator coordinates. -/
theorem mbqcSplitPlacement_appendScratch (m k base : ℕ) (hd : base + k ≤ m) :
    appendScratchPlacement (wireOffset base hd) (k * 7) =
      mbqcSplitPlacement (n := m + k * 7) k base m hd (Nat.le_refl _) := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  induction i using Fin.addCases with
  | left j =>
    simp only [appendScratchPlacement_data, mbqcSplitPlacement_val, Fin.val_castAdd, if_pos j.isLt]
    rfl
  | right j =>
    have hRight : ¬(Fin.natAdd k j).val < k := by change ¬k + j.val < k; omega
    rw [appendScratchPlacement_scratch, mbqcSplitPlacement_val, if_neg hRight]
    change m + j.val = m + (k + j.val - k)
    omega

theorem referenceMarginal_appendZero_rankOne {m k : ℕ}
    (e : Fin k ↪ Fin m) (q : ℕ) (ψ : QState m) (base : QState k) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    let full := appendZeroState ψ q
    let expected := appendZeroState base q
    referenceMarginal (appendScratchPlacement e q) (Matrix.vecMulVec full (star full)) =
      (weight : ℂ) • Matrix.vecMulVec expected (star expected) := by
  dsimp only
  rw [referenceMarginal_appendZero, hMarginal]
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, appendZeroState, star_mul]
  ring

/-- An arbitrary physical branch after the original source prefix feeds
the compact adaptive effect through its ordered data and scratch marginal. -/
theorem runFrom_placedMBQC_marginal_after_prefix {n : ℕ} (base work : ℕ) (copies : List MBQCDimensions)
    (hd : base + mbqcVertexCount copies ≤ work) (hw : work + mbqcVertexCount copies * 7 ≤ n)
    (front : List (RoundStep n)) (next : Transcript → Str) (accept : Transcript → Bool)
    (k : ℕ) (tr : Transcript) (ψ : QState n) :
    let total := mbqcVertexCount copies
    let E := mbqcSplitPlacement total base work hd hw
    let tail := placedMBQCSteps (n := n) base work copies hd hw
    runFrom (party next accept) ⟨n, front ++ (tail.1 ++ tail.2)⟩ (some [true]) front.length k tr ψ =
      ((adaptiveEffect (compactMBQCProver copies) next accept 0 k tr) *
        referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  let P := compactMBQCProver copies
  let E := mbqcSplitPlacement (mbqcVertexCount copies) base work hd hw
  let tail := placedMBQCSteps (n := n) base work copies hd hw
  have h := runFrom_after_prefix (remapProver P E) front next accept 0 k tr ψ
  rw [Nat.add_zero] at h
  change runFrom (party next accept) ⟨n, front ++ (tail.1 ++ tail.2)⟩ (some [true]) front.length k tr ψ = _
  rw [show tail.1 ++ tail.2 = (remapProver P E).steps from placedMBQCSteps_full_remap base work copies hd hw, h]
  exact runFrom_placed_marginal P E next accept 0 k tr ψ

/-- Once a routed prefix branch has an ideal active data marginal, the
actual placed MBQC continuation sees exactly the keyed compact input with
fresh zero scratch and the original prefix Born weight. -/
theorem runFrom_placedMBQC_after_prefix {m : ℕ} (base : ℕ) (copies : List MBQCDimensions)
    (fits : base + mbqcVertexCount copies ≤ m)
    (front : List (RoundStep (m + mbqcVertexCount copies * 7)))
    (next : Transcript → Str) (accept : Transcript → Bool) (k : ℕ) (tr : Transcript)
    (ψ : QState m) (initial : QState (mbqcVertexCount copies)) (weight : ℝ)
    (hMarginal : referenceMarginal (wireOffset base fits) (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec initial (star initial)) :
    let total := mbqcVertexCount copies
    let n := m + total * 7
    let p := placedMBQCSteps (n := n) base m copies fits (Nat.le_refl n)
    runFrom (party next accept) ⟨n, front ++ (p.1 ++ p.2)⟩ (some [true]) front.length k tr
      (appendZeroState ψ (total * 7)) =
      weight * runFrom (party next accept) (compactMBQCProver copies) (some [true]) 0 k tr
        (appendZeroState initial (total * 7)) := by
  let total := mbqcVertexCount copies
  let n := m + total * 7
  let E := appendScratchPlacement (wireOffset base fits) (total * 7)
  let P := compactMBQCProver copies
  let p := placedMBQCSteps (n := n) base m copies fits (Nat.le_refl n)
  have hEmbed : E = mbqcSplitPlacement (n := n) total base m fits (Nat.le_refl _) :=
    mbqcSplitPlacement_appendScratch m total base fits
  have hSteps : p.1 ++ p.2 = (remapProver P E).steps := by
    rw [hEmbed]
    exact placedMBQCSteps_full_remap base m copies fits (Nat.le_refl n)
  change runFrom (party next accept) ⟨n, front ++ (p.1 ++ p.2)⟩ (some [true]) front.length k tr
    (appendZeroState ψ (total * 7)) = _
  rw [hSteps]
  exact runFrom_placed_rankOne_after_prefix P E front next accept k tr (appendZeroState ψ (total * 7))
    (appendZeroState initial (total * 7)) weight
    (referenceMarginal_appendZero_rankOne (wireOffset base fits) _ ψ initial weight hMarginal)

/-- The ideal retained branch feeds the actual appended MBQC program
directly, with the literal per-vertex private key, its original Bell
report weight and all workspace initialized exactly to zero. -/
theorem rspIdealRoutedReply_MBQCContinuation {n r : ℕ} [NeZero r]
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (data : ℕ) (hOrder : ∀ v, (output v).val = data + (rspTagVertexOrder r v).val)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw keyTape : Str) (copies : List MBQCDimensions) (hCount : mbqcVertexCount copies ≤ r * r)
    (fits : data + mbqcVertexCount copies ≤ n)
    (front : List (RoundStep (n + mbqcVertexCount copies * 7)))
    (next : Transcript → Str) (accept : Transcript → Bool) (rounds : ℕ) (tr : Transcript) :
    let total := mbqcVertexCount copies
    let width := n + total * 7
    let tail := placedMBQCSteps (n := width) data n copies fits (Nat.le_refl width)
    let tag := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let ψ : QState n := fun x => if tag.outW.map x = raw then runLayered tag.circ input x else 0
    runFrom (party next accept) ⟨width, front ++ (tail.1 ++ tail.2)⟩ (some [true]) front.length rounds tr
      (appendZeroState ψ (total * 7)) =
      bornWeight ψ * runFrom (party next accept) (compactMBQCProver copies) (some [true]) 0 rounds tr
        (appendZeroState (rspMBQCPaddedInput log total keyTape) (total * 7)) := by
  let total := mbqcVertexCount copies
  let out := (rspTagVertexOrder r).symm.toEmbedding.trans output
  let active := (Fin.castLEEmb hCount).trans out
  have hActive : active = wireOffset data fits := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (output ((rspTagVertexOrder r).symm (Fin.castLE hCount i))).val = data + i.val
    simp only [hOrder, Equiv.apply_symm_apply, Fin.val_castLE]
  let tag := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
  let input := chronologicalBankInput r log hKeep hb hn bank unused
  let ψ : QState n := fun x => if tag.outW.map x = raw then runLayered tag.circ input x else 0
  let initial := rspMBQCPaddedInput log total keyTape
  have hMarginal : referenceMarginal active (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec initial (star initial) :=
    rspIdealRoutedReply_activeMBQC log hKeep hCount hb hn bank output hOutput unused hUnused raw keyTape
  rw [hActive] at hMarginal
  exact runFrom_placedMBQC_after_prefix data copies fits front next accept rounds tr ψ initial (bornWeight ψ) hMarginal

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeConditionalDrift


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes

noncomputable def physicalScoreSlack (bits : ℕ) (η : ℝ) : ℝ :=
  η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹

/-- Incorporate the win-probability slack into the affine failure bound,
so it remains valid even when the approximate score is above the optimum. -/
noncomputable def physicalDriftSlack (bits : ℕ) (η ζ : ℝ) : ℝ :=
  let a := physicalScoreSlack bits η
  let C := canonicalPreparationConstant
  a + C * (a + ((2 : ℝ) ^ bits)⁻¹ + η) + (1 + C) * ζ

/-- Convert the checked one-attempt estimate on the actual prepared state
to a drift bound for the normalized conditional counter process. -/
theorem physicalSourceConditionalDrift {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (active : Bool) (w bad η ζ r : ℝ)
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hr : 0 ≤ r)
    (hScore : sampledCliffordScore S κ L (bits + 120) first B ψ decode ≤
      (22 + Real.sqrt 2) / 24 + physicalScoreSlack bits η)
    (hFailure : physicalSourceFailure S κ L first B ψ decode anchor axes ≤
      canonicalPreparationConstant *
        (max ((22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits + 120) first B ψ decode) 0 +
          ((2 : ℝ) ^ bits)⁻¹ + η))
    (hW : |w - sampledCliffordScore S κ L (bits + 120) first B ψ decode| ≤ ζ)
    (hBad : |bad - physicalSourceFailure S κ L first B ψ decode anchor axes| ≤ ζ) :
    let ω := (22 + Real.sqrt 2) / 24
    let ε := physicalDriftSlack bits η ζ
    w ≤ ω + ε ∧ (if active then r * bad else 0) ≤ r * canonicalPreparationConstant * (ω - w) + r * ε := by
  let W := sampledCliffordScore S κ L (bits + 120) first B ψ decode
  let P := physicalSourceFailure S κ L first B ψ decode anchor axes
  let ω := (22 + Real.sqrt 2) / 24
  let a := physicalScoreSlack bits η
  let C := canonicalPreparationConstant
  let h := a + C * (a + ((2 : ℝ) ^ bits)⁻¹ + η)
  have ha : 0 ≤ a := by unfold a physicalScoreSlack; positivity
  have hC : 0 ≤ C := by unfold C canonicalPreparationConstant; positivity
  have hC₀ : 0 ≤ C * (((2 : ℝ) ^ bits)⁻¹ + η) := by positivity
  have hCore : 0 ≤ C * (a + ((2 : ℝ) ^ bits)⁻¹ + η) := by positivity
  have hSlack : max a (C * a) ≤ h := max_le
    (le_add_of_nonneg_right hCore)
    (by dsimp only [h]; nlinarith only [ha, hC₀])
  have hGap : max (ω - W) 0 ≤ ω - W + a := by
    apply max_le
    · linarith
    · change W ≤ ω + a at hScore
      linarith
  have hAff : P ≤ C * (ω - W) + h := calc
    _ ≤ C * (max (ω - W) 0 + ((2 : ℝ) ^ bits)⁻¹ + η) := hFailure
    _ ≤ C * (ω - W + a + ((2 : ℝ) ^ bits)⁻¹ + η) := by gcongr
    _ ≤ _ := by dsimp only [h]; nlinarith only [ha]
  exact source_conditional_rate_bounds active w W bad P ω C a h ζ r hC hζ hr hSlack hScore hAff hW hBad

/-- An exact conditional experiment is compared with the no-advice native
repeated prefix. The two effect values give the local test and bad keep rates. -/
theorem physicalPrefixConditionalDrift {n k d : ℕ} (S : QFHEScheme) (κ L bits reps : ℕ)
    (first B : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (active : Bool)
    (payload : Fin k ↪ Fin d) (event : Fin d) (hSep : ∀ j, payload j ≠ event)
    (program : Layered d) (win failure : Matrix (Qubits k) (Qubits k) ℂ)
    (η γ ζ r : ℝ) (hη : 0 ≤ η) (hγ : 0 < γ) (hζ : 0 < ζ) (hr : 0 ≤ r)
    (hEvent : γ ≤ eventProbability event (runLayered program (zeroState d)))
    (hRepeats : Real.log (1 / ζ) / γ ≤ reps)
    (hEffectCond : ∀ M ∈ ({win, failure} : Set (Matrix (Qubits k) (Qubits k) ℂ)),
      conditionalEffect payload event (runLayered program (zeroState d)) M ∈ Set.Icc 0 1)
    (hEffectFallback : ∀ M ∈ ({win, failure} : Set (Matrix (Qubits k) (Qubits k) ℂ)),
      (fallbackEffect M).re ∈ Set.Icc 0 1)
    (hWin : circuitEffect reps payload event hSep program win =
      sampledCliffordScore S κ L (bits + 120) first B ψ decode)
    (hFail : circuitEffect reps payload event hSep program failure =
      physicalSourceFailure S κ L first B ψ decode anchor axes)
    (hScore : sampledCliffordScore S κ L (bits + 120) first B ψ decode ≤
      (22 + Real.sqrt 2) / 24 + physicalScoreSlack bits η)
    (hFailure : sourceAttemptFailure S κ L first B ψ decode anchor axes ≤
      canonicalPreparationConstant *
        (max ((22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits + 120) first B ψ decode) 0 +
          ((2 : ℝ) ^ bits)⁻¹ + η)) :
    let ω := (22 + Real.sqrt 2) / 24
    let ε := physicalDriftSlack bits η ζ
    let w := conditionalEffect payload event (runLayered program (zeroState d)) win
    let bad := conditionalEffect payload event (runLayered program (zeroState d)) failure
    w ≤ ω + ε ∧ (if active then r * bad else 0) ≤ r * canonicalPreparationConstant * (ω - w) + r * ε := by
  have hDrift (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : M ∈ ({win, failure} : Set _)) :
      |conditionalEffect payload event (runLayered program (zeroState d)) M -
        circuitEffect reps payload event hSep program M| ≤ ζ := by
    rw [abs_sub_comm]
    exact circuit_effect_error reps payload event hSep program M γ ζ hγ hζ hEvent hRepeats
      (hEffectCond M hM) (hEffectFallback M hM)
  have hW := hDrift win (by simp)
  have hB := hDrift failure (by simp)
  rw [hWin] at hW
  rw [hFail] at hB
  apply physicalSourceConditionalDrift S κ L bits first B ψ decode anchor axes active _ _ η ζ r
    hη hζ.le hr hScore _ hW hB
  simpa only [physicalSourceFailure_eq] using hFailure

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFilteredDefect


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The retained response to a given question, keeping only a selected
set of its original first-response records. -/
noncomputable def nativeSourceFilteredQuestion {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    RetainedDensity n :=
  ∑ r ∈ records,
    let K := (retainedRecordOperator S κ L first next anchor q r).submatrix (retainedLayoutBasis n) id
    K * ρ * Kᴴ

/-- A selected physical branch assigns each source record its original
label. The good variant applies the exact preparation projector before
carrying the record into the remaining experiment. -/
noncomputable def nativeSourceFilteredLabels {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (records : Finset (SourceRecord S κ L first))
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) : RetainedLabelBlocks n :=
  fun v => ∑ r ∈ records,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let K := if good then nativeDefectSideOperator S κ L first next anchor axes decode true r
        else retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
      K * ρ * Kᴴ
    else 0

private theorem cvqcPrivate16_source_submatrix_sum {I A B C D : Type*}
    (records : Finset I) (term : I → Matrix A B ℂ) (f : C → A) (g : D → B) :
    (∑ r ∈ records, term r).submatrix f g = ∑ r ∈ records, (term r).submatrix f g := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]

private theorem cvqcPrivate16_submatrix_conjugation {A B C : Type*} [Fintype A] (K : Matrix B A ℂ) (ρ : Matrix A A ℂ)
    (f : C → B) : (K * ρ * Kᴴ).submatrix f f = K.submatrix f id * ρ * (K.submatrix f id)ᴴ := by
  rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
    Matrix.submatrix_mul K ρ f id id Function.bijective_id,Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]

private theorem cvqcPrivate16_nativeSourceFilteredLabels_forget {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (records : Finset (SourceRecord S κ L first))
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let K (r : SourceRecord S κ L first) :=
      if good then nativeDefectSideOperator S κ L first next anchor axes decode true r
      else retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
    forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor axes decode good records ρ) =
      ∑ r ∈ records, let M := (K r).submatrix (retainedLayoutBasis n) id; M*ρ*Mᴴ := by
  intro K
  let label (r : SourceRecord S κ L first) := preparationBits (oldSourceLabel S κ L first axes decode r)
  let e := retainedLayoutBasis n
  change ((∑ v : Qubits 9, ∑ r ∈ records, if v = label r then K r * ρ * (K r)ᴴ else 0)).submatrix e e = _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,cvqcPrivate16_source_submatrix_sum,cvqcPrivate16_submatrix_conjugation]
  rfl

theorem nativeSourceFilteredReal_forget {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor axes decode false records ρ) =
      nativeSourceFilteredQuestion S κ L first next anchor (preparationQuestion 9 axes) records ρ :=
  cvqcPrivate16_nativeSourceFilteredLabels_forget S κ L first next anchor axes decode false records ρ

theorem nativeSourceFilteredGood_reconstructed {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true records ρ
    measureRetainedLabel n axes (forgetRetainedLabel n G) = G := by
  intro G
  unfold G
  rw [cvqcPrivate16_nativeSourceFilteredLabels_forget]
  simp only [if_true,map_sum]
  funext v
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  exact nativeSourceRawGood_reconstructed S κ L first next anchor axes decode r ρ v

theorem nativeSourceFilteredGood_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (i : Fin 19)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true records ρ
    sourceTwirlTerm (nativeTwirlGenerator n) i.val (forgetRetainedLabel n G) = 0 := by
  intro G
  unfold G
  rw [cvqcPrivate16_nativeSourceFilteredLabels_forget]
  simp only [if_true,map_sum]
  have h (r : SourceRecord S κ L first) := nativeSourceRawGood_twirlTerm_zero S κ L first next anchor axes decode r i ρ hAxis
  simp only [nativeSourceRawGoodOperator] at h
  simp only [h,Finset.sum_const_zero]

/-- The physical source defect splits before the complete original
public record is discarded. Each counterfactual question uses its own
set of records, so conditioning on a sent packet and raw reply is
allowed without conditioning on private encryption coins. -/
theorem nativeSourceFilteredDefect_decomposition {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let realRequest := preparationQuestion 9 axes
    let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false (select realRequest) ρ
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true (select realRequest) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W => state (forcedSourceQuestion i W))
    let projected (i : Fin 19) := sourceAxisMean (fun W =>
      forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor (forcedSourceAxes i W)
        decode true (select (forcedSourceQuestion i W)) ρ))
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl (state reference)) =
      ((R - G) - J (forgetRetainedLabel n (R - G)) + J (∑ i, T i (alternate i - projected i))) +
      J ((state realRequest - state reference) + ∑ i, T i (state reference - alternate i)) := by
  intro realRequest state R G alternate projected J T
  have hGood : J (forgetRetainedLabel n G) = G :=
    nativeSourceFilteredGood_reconstructed S κ L first next anchor axes decode (select realRequest) ρ
  have hReal : forgetRetainedLabel n R = state realRequest :=
    nativeSourceFilteredReal_forget S κ L first next anchor axes decode (select realRequest) ρ
  have hProjected (i : Fin 19) : T i (projected i) = 0 := by
    unfold T projected sourceAxisMean
    simp only [map_smul,map_sum]
    have h (W : SourceAxisRequest) := nativeSourceFilteredGood_twirlTerm_zero S κ L first next anchor (forcedSourceAxes i W)
      decode (select (forcedSourceQuestion i W)) ρ i (Function.update_self _ _ _)
    dsimp only at h
    simp only [h,Finset.sum_const_zero,smul_zero]
  have h := source_defect_decomposition_at (forgetRetainedLabel n) J T R G (state reference) _
    alternate projected hGood (nativeSourceTwirl_telescopes (state reference)) hProjected
  rw [hReal] at h
  exact h

/-- One signed source contribution, retaining the same original
first-response record and the same decoded answer on both sides. -/
noncomputable def nativeSourceFilteredPair {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (pair : Fin 3) : RetainedLabelBlocks n :=
  fun v => ∑ r ∈ records,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let M := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r
      let N := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r
      M * ρ * Nᴴ
    else 0

theorem nativeSourceFilteredPair_sum {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false records ρ
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true records ρ
    R - G = ∑ pair : Fin 3, nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair := by
  intro R G
  funext v
  simp only [R,G,nativeSourceFilteredLabels,nativeSourceFilteredPair,Pi.sub_apply,Finset.sum_apply,
    Fin.sum_univ_three,Bool.false_eq_true,if_false,if_true,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split
  · let K := retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
    let G := nativeDefectSideOperator S κ L first next anchor axes decode true r
    let D := nativeDefectSideOperator S κ L first next anchor axes decode false r
    have h : K = G + D := by
      simp only [K,G,D,nativeDefectSideOperator,if_true,Bool.false_eq_true,if_false,Matrix.sub_mul,
        Matrix.one_mul,add_sub_cancel]
    change K*ρ*Kᴴ - G*ρ*Gᴴ = G*ρ*Dᴴ + D*ρ*Gᴴ + D*ρ*Dᴴ
    rw [h]
    simp only [Matrix.conjTranspose_add,Matrix.add_mul,Matrix.mul_add]
    abel
  · simp

/-- The paper's family at one exact public-record event, including its
forced-question mixture. Each auxiliary question is filtered using its
own encrypted public transcript and raw response. -/
noncomputable def nativeSourceFilteredFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) : RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let D := nativeSourceFilteredPair S κ L first next anchor axes decode (select (preparationQuestion 9 axes)) ρ f.2
    if f.1.2 then measureRetainedLabel n axes (forgetRetainedLabel n D) else D
  | some i =>
    let D := sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W)
        decode (select (forcedSourceQuestion i W)) ρ f.2))
    defectOuterMap n axes i f.1.2 D

private theorem cvqcPrivate16_sum_nativeSourceFilteredFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let request := preparationQuestion 9 axes
    let J := measureRetainedLabel n axes
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false (select request) ρ
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true (select request) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W =>
      nativeSourceFilteredQuestion S κ L first next anchor (forcedSourceQuestion i W) (select (forcedSourceQuestion i W)) ρ)
    let projected (i : Fin 19) := sourceAxisMean (fun W =>
      forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor (forcedSourceAxes i W)
        decode true (select (forcedSourceQuestion i W)) ρ))
    (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFilteredFamily S κ L first next
      anchor axes decode select ρ f) = (R-G)-J (forgetRetainedLabel n (R-G)) +
        J (∑ i, sourceTwirlTerm (nativeTwirlGenerator n) i.val (alternate i - projected i)) := by
  intro request J R G alternate projected
  simp only [Fintype.sum_prod_type,Fintype.sum_option]
  congr 1
  · rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient,Option.isSome_none,Bool.false_eq_true,if_true,if_false,mul_one,
      neg_one_smul,one_smul,nativeSourceFilteredFamily]
    let B (p : Fin 3) := nativeSourceFilteredPair S κ L first next anchor axes decode (select request) ρ p
    have hB : (∑ p, B p) = R-G :=
      (nativeSourceFilteredPair_sum S κ L first next anchor axes decode (select request) ρ).symm
    change (∑ p, -J (forgetRetainedLabel n (B p))) + ∑ p, B p = _
    rw [Finset.sum_neg_distrib,← map_sum,← map_sum,hB]
    abel
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient,Option.isSome_some,Bool.false_eq_true,if_true,if_false,neg_one_mul,
      one_mul,nativeSourceFilteredFamily]
    let B (p : Fin 3) := sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W)
        decode (select (forcedSourceQuestion i W)) ρ p))
    let C (b : Bool) := defectOuterMap n axes i b
    let D := alternate i - projected i
    have hB : (∑ p, B p) = D := by
      unfold B D alternate projected sourceAxisMean
      rw [← Finset.smul_sum,Finset.sum_comm,← smul_sub,← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro W _
      rw [← map_sum,← nativeSourceFilteredPair_sum, map_sub,nativeSourceFilteredReal_forget]
      rfl
    let E (b : Bool) := ((1 / 2 : ℝ)^i.val) •
      ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins) D
    have hC (b : Bool) : C b D = J (E b) := by
      simp only [C,defectOuterMap,J,E,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
    change ((∑ p, (-(1 / 2 : ℝ)) • C true (B p)) + ∑ p, (1 / 2 : ℝ) • C false (B p)) = _
    calc
      _ = (-(1 / 2 : ℝ)) • C true D + (1 / 2 : ℝ) • C false D := by
        simp only [← Finset.smul_sum,← map_sum,hB]
      _ = (1 / 2 : ℝ) • (C false D - C true D) := by module
      _ = J ((1 / 2 : ℝ) • (E false - E true)) := by
        rw [J.map_smul,J.map_sub,← hC false,← hC true]
      _ = _ := (congrArg J (nativeSourceTwirlTerm_eq n i D)).symm

/-- The source instrument on any fixed selection of actual public
records has the exact 120-family expansion and its hiding residual. -/
theorem nativeSourceFilteredDefect_120 {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let request := preparationQuestion 9 axes
    let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false (select request) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W => state (forcedSourceQuestion i W))
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl (state reference)) =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFilteredFamily S κ L first next
        anchor axes decode select ρ f) +
      J ((state request - state reference) + ∑ i, T i (state reference - alternate i)) := by
  intro request state R alternate J T
  have h := nativeSourceFilteredDefect_decomposition S κ L first next anchor axes decode reference select ρ
  have hsum := cvqcPrivate16_sum_nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ
  exact h.trans (congrArg (fun D => D + J ((state request - state reference) + ∑ i,
    T i (state reference - alternate i))) hsum.symm)

private theorem cvqcPrivate16_nativeSourceRawQuestion_zero_row {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9) (r : SourceRecord S κ L first)
    (x : Qubits (regularTagWidth n)) (y : Qubits n) (j : Fin regularTagCount)
    (hx : x (NativeFiniteChoice.cleanWire (n+1) regularTagCount j) = true) :
    retainedRecordOperator S κ L first next anchor q r (retainedLayoutBasis n x) y = 0 := by
  have h := retainedRecordOperator_mulVec S κ L first next anchor q r (Pi.single y 1)
  rw [Matrix.mulVec_single_one] at h
  change (retainedRecordOperator S κ L first next anchor q r).col y (retainedLayoutBasis n x) = 0
  rw [h]
  let ψ := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9)
    first (q.fixedCode (Question.frameWidth 9)) (Pi.single y 1) r
  change retainedSignedDataChart n ψ ((retainedLayoutBasis n).symm (retainedLayoutBasis n x)) = 0
  rw [Equiv.symm_apply_apply]
  exact retainedSignedDataChart_clean _ x j hx

/-- The record-selected original quantum response starts in the clean
native layout used by the virtual ideal preparation. -/
theorem nativeSourceFilteredQuestion_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    RetainedCleanDensity (nativeSourceFilteredQuestion S κ L first next anchor q records ρ) := by
  intro x y j h
  unfold nativeSourceFilteredQuestion
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  rcases h with hx | hy
  · have h0 (a : Qubits n) := cvqcPrivate16_nativeSourceRawQuestion_zero_row S κ L first next anchor q r x a j hx
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,h0,zero_mul,Finset.sum_const_zero]
  · have h0 (a : Qubits n) := cvqcPrivate16_nativeSourceRawQuestion_zero_row S κ L first next anchor q r y a j hy
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,h0,star_zero,mul_zero,
      Finset.sum_const_zero]

/-- The actual ideal-call Kraus operators reproduce the filtered
reference response followed by the twirl and reconstructed answer. The
first record is selected before the independent private twirl. -/
theorem nativeSourceFilteredIdeal_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    let state := nativeSourceFilteredQuestion S κ L first next anchor reference records ρ
    let J := measureRetainedLabel n axes
    (∑ c : IdealTwirlCoins, ∑ r ∈ records,
      let K := nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r)
      K*ρ*Kᴴ) = J (nativeDephaseTwirl state) v := by
  intro state J
  let K (r : records) := retainedRecordOperator S κ L first next anchor reference r.val
  let U (c : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n c)
  let P (a : Qubits 9) := sourceExtractionProjector axes a (RetainedMemory n)
  let w : ℂ := ↑(Real.sqrt ((1 / 2 : ℝ)^19))
  have hGram : star w * w = ((1 / 2 : ℝ)^19 : ℝ) := by
    unfold w
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  have hL : retainedLayoutMatrix state = krausApply K ρ := by
    unfold state nativeSourceFilteredQuestion retainedLayoutMatrix krausApply
    simp only [cvqcPrivate16_source_submatrix_sum]
    let f (r : SourceRecord S κ L first) :=
      retainedRecordOperator S κ L first next anchor reference r * ρ *
        (retainedRecordOperator S κ L first next anchor reference r)ᴴ
    change _ = ∑ r : records, f r.val
    rw [Finset.sum_coe_sort records f]
    apply Finset.sum_congr rfl
    intro r _
    unfold f
    rw [← cvqcPrivate16_submatrix_conjugation]
    simp only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  calc
    _ = krausApply (projectedTwirlOperator w P U K v) ρ := by
      unfold krausApply
      rw [Fintype.sum_prod_type (fun z : IdealTwirlCoins × records =>
        projectedTwirlOperator w P U K v z * ρ * (projectedTwirlOperator w P U K v z)ᴴ)]
      apply Finset.sum_congr rfl
      intro c _
      let f (r : SourceRecord S κ L first) :=
        nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r) * ρ *
          (nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r))ᴴ
      change (∑ r ∈ records, f r) = (∑ r : records, f r.val)
      exact (Finset.sum_coe_sort records f).symm
    _ = P v * dephaseDepolarizedSource (retainedLayoutMatrix state) * P v := by
      rw [projectedTwirlOperator_apply w P U K (fun a => sourceExtractionProjector_hermitian axes a _) v ρ,
        hGram, ← hL]
      have hMean := retainedIdealTwirlWord_average state
      exact congrArg (fun X => P v * X * P v) hMean
    _ = _ := (measureRetainedLabel_ideal_branch axes v state
      (nativeSourceFilteredQuestion_clean S κ L first next anchor reference records ρ)).symm

end QSampVerif.HNTest.NativeLabel

end


