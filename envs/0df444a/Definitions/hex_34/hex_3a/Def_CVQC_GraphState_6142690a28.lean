-- Prove2me | Definitions.hex_34.hex_3a.Def_CVQC_GraphState_6142690a28
-- name    : CVQC_GraphState_6142690a28
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:48:44.489906+00:00
-- url     : https://prove2.me/theorems/343ab4ae-6ea3-56f4-bf0d-8c413ccac3b5
-- title:
--   Ranked low leaves and original four-fold inputs
-- statement:
--   The ranked low-leaf estimates, complement masses, uniform four-fold input weights, and the recorded original roster witness.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativeGraphFourCCZHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourCCZHandoff.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves.lean), [Lem_QSampVerif_ProtocolNativeGraphFourComplementMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourComplementMass.lean), [Lem_QSampVerif_ProtocolNativeGraphFourUniformInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourUniformInput.lean), [Lem_QSampVerif_ProtocolNativeGraphFourInputWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourInputWeight.lean), [Lem_QSampVerif_ProtocolNativeGraphFourRosterWitness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourRosterWitness.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourCCZHandoff.lean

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

import Definitions.hex_0b.hex_b7.Def_CVQC_GraphStatePristineGraphCut
import Definitions.hex_2a.hex_4b.Def_CVQC_GraphStateRankedGraphHigh
import Definitions.hex_7d.hex_b4.Def_CVQC_GraphStatePristineLowComparison
import Definitions.hex_d4.hex_43.Def_CVQC_Protocol_ba6a9c08b2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourCCZHandoff


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate11_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate11_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate11_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate11_Key (n : ℕ) := cvqcPrivate11_Word n × cvqcPrivate11_Word n
private abbrev cvqcPrivate11_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate11_Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate11_Word (jobs[j].resourceRows v) → ℂ

variable {v d bits base ambient sourceRounds gates reports : ℕ}
  {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
  (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- At a passing original Four cell, its retained padded root and
the exact unopened graph CCZ pad fiber give the actual ambient input
of the original decoration. The spectator continues through the same
rectangular ciphertext operator. -/
theorem originalGraphFour_paddedCCZInput
    (css : ∀ i : cvqcPrivate11_FourJobs jobs, AddSubgroup (cvqcPrivate11_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate11_FourJobs jobs → ℂ)
    (root : ∀ i : cvqcPrivate11_FourJobs jobs, cvqcPrivate11_Key (originalRosterWidth jobs v i))
    (hRoot : R.originalRosterKeyTape.1 = root)
    (p : cvqcPrivate11_Rows v d jobs → ZMod 2 × ZMod 2) (columns : cvqcPrivate11_Columns v d jobs)
    {S O : Type*} [Fintype S] [DecidableEq S] (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O (FourOriginalRosterWords d (originalRosterWidth jobs v) (cvqcPrivate11_Cuts jobs d) ×
      ((OriginalRosterCCZRows v d jobs → Bool) × S)) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate11_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let c := (originalRosterSelectedGraphPadSplit v d jobs p).2
    let η' := aux *ᵥ η
    let padded := originalRosterGraphPaddedColumns p columns
    (∀ i : cvqcPrivate11_FourJobs jobs, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (css i) (s i)) →
    G *ᵥ (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η) =
      R.originalRosterAfterFourCCZOuter η' G *ᵥ R.originalRosterAfterFourCCZCipher padded := by
  intro width pattern c η' padded hFrame
  have hPad : mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement padded η' := originalRosterCCZGraphComplement_selectedPads p aux columns η
  rw [hPad,← hRoot]
  exact R.originalRosterAfterFourCCZOuter_mulVec css s hFrame padded η' G

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves


set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

noncomputable section

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev cvqcPrivate14_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate14_Pauli (p : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j)
private abbrev cvqcPrivate14_Roots (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length

/-- The physical high event for an original preparation job uses its
unrevealed copy bank and excludes the marked source copies. -/
def originalRosterGraphHighEvent {K : ℕ} (j : Fin jobs.length) (marks : Finset (Fin K))
    (pauli : cvqcPrivate14_Pauli (cvqcPrivate14_Plans v d bits π jobs tapes)) (cutoff : ℕ) : Bool :=
  decide (cutoff < (mbqcOriginalRosterDetectableSupport (cvqcPrivate14_Plans v d bits π jobs tapes)
    (R.originalRosterJobCopyBank j) (mbqcTouchedCopies (cvqcPrivate14_Plans v d bits π jobs tapes) marks) pauli).card)

/-- The event charged in a conditional rank and color average is the
same event that controls the accepted roster's selected leaves. -/
theorem originalRosterGraphHighEvent_ranked {K : ℕ} (j : Fin jobs.length)
    (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (jobs[j].copies d))) (colors : Qubits (jobs[j].copies d))
    (hBefore : before.length = ((jobs.take j.val).map fun k => k.copies d).sum)
    (marks : Finset (Fin K)) (cutoff : ℕ) :
    let p := cvqcPrivate14_Plans v d bits π jobs tapes
    let q := originalRankedPreparationPlans jobs[j] v d bits π before after order rank colors
    ∀ (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (pauli : cvqcPrivate14_Pauli p),
    let addr := originalRankedPreparationCopy jobs[j] v d bits π before after order rank colors
    R.originalRosterGraphHighEvent j marks pauli cutoff =
      decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport q addr marks
        (mbqcOriginalRosterGeometryPauli h pauli)).card) := by
  intro p q h pauli addr
  unfold originalRosterGraphHighEvent
  rw [R.originalRankedPreparationDetectedSupport_literal j before after order rank colors hBefore marks h pauli]
  rfl

private theorem cvqcPrivate14_originalRosterGraphLowBudget {K μ : ℕ} (hDepth : d = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ))
    (pauli : cvqcPrivate14_Pauli (cvqcPrivate14_Plans v d bits π jobs tapes)) (j : Fin jobs.length)
    (hLow : R.originalRosterGraphHighEvent j marks pauli (μ^3) = false) :
    let p := cvqcPrivate14_Plans v d bits π jobs tapes
    let bank := R.originalRosterJobCopyBank j
    let touched := mbqcTouchedCopies p marks
    (bank ∩ touched).card + (mbqcOriginalRosterDetectableSupport p bank touched pauli).card < 2^d := by
  intro p bank touched
  have hSelected : (bank ∩ touched).card ≤ 2*(8*μ) :=
    (Finset.card_le_card Finset.inter_subset_right).trans ((mbqcTouchedCopies_card_le p marks).trans hMarks)
  have hDetected : (mbqcOriginalRosterDetectableSupport p bank touched pauli).card ≤ μ^3 :=
    Nat.le_of_not_gt (of_decide_eq_false hLow)
  have hDepthBound : μ^3+2*(8*μ)+1 ≤ 2^d := by
    rw [hDepth]
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  omega

/-- The actual retained original Four leaves on a low graph record
carry fewer arbitrary factors than the distillation distance. -/
theorem originalRosterGraphFourFault_below_of_low {K μ : ℕ} (hDepth : d = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ))
    (pauli : cvqcPrivate14_Pauli (cvqcPrivate14_Plans v d bits π jobs tapes)) (i : Fin (fourPreparationJobIndices jobs).length)
    (hLow : R.originalRosterGraphHighEvent (originalRosterJobIndex jobs i) marks pauli (μ^3) = false) :
    ((Finset.univ : Finset (Fin (4^d))).filter (fun l => R.originalRosterGraphFourFault marks pauli i l = true)).card < 2^d :=
  (R.originalRosterGraphFourFault_card_le marks pauli i).trans_lt
    (R.cvqcPrivate14_originalRosterGraphLowBudget hDepth marks hMarks pauli (originalRosterJobIndex jobs i) hLow)

/-- Restrict the same witnessed set of original graph faults to the
native CCZ root and leaf order of the original forest. -/
def originalRosterGraphCCZFault {K : ℕ} (marks : Finset (Fin K)) (pauli : cvqcPrivate14_Pauli (cvqcPrivate14_Plans v d bits π jobs tapes))
    (i : cvqcPrivate14_Roots jobs) (l : Fin (14^d)) : Bool :=
  decide (⟨originalCCZRosterJobIndex jobs i,originalCCZRosterLeafIndex d i l⟩ ∈ R.originalRosterGraphRecordBad marks pauli)

/-- The original graph columns outside the witnessed bad set are
clean in the exact root and leaf order of the unopened CCZ forest. -/
theorem originalRosterGraphCCZFault_clean {K : ℕ} (marks : Finset (Fin K)) (pauli : cvqcPrivate14_Pauli (cvqcPrivate14_Plans v d bits π jobs tapes))
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ)
    (hClean : ∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks pauli →
      ∃ c : ℂ, columns a.1 a.2 = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) :
    ∀ (i : cvqcPrivate14_Roots jobs) (l : Fin (14^d)), R.originalRosterGraphCCZFault marks pauli i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ c : ℂ, columns j (originalCCZRosterLeafIndex d i l) = c • jobs[j].plainResourceColumn v (R.originalJobSecret j) π := by
  intro i l hf j
  exact hClean ⟨j,originalCCZRosterLeafIndex d i l⟩ (of_decide_eq_false hf)

/-- The actual unopened CCZ leaves inherit the low-event bound in
the same numbering used by the forest's initial pad ledger. -/
theorem originalRosterGraphCCZFault_below_of_low {K μ : ℕ} (hDepth : d = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ)) (pauli : cvqcPrivate14_Pauli (cvqcPrivate14_Plans v d bits π jobs tapes))
    (i : cvqcPrivate14_Roots jobs)
    (hLow : R.originalRosterGraphHighEvent (originalCCZRosterJobIndex jobs i) marks pauli (μ^3) = false) :
    ((Finset.univ : Finset (Fin (14^d))).filter (fun l => R.originalRosterGraphCCZFault marks pauli i l = true)).card < 2^d := by
  let j := originalCCZRosterJobIndex jobs i
  let E := (originalCCZRosterLeafIndex d i).toEmbedding
  let bad := R.originalRosterGraphRecordBad marks pauli
  let fault := (Finset.univ : Finset (Fin (14^d))).filter fun l => R.originalRosterGraphCCZFault marks pauli i l = true
  let target := (Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter fun l => ⟨j,l⟩ ∈ bad
  have hMap : fault.map E ⊆ target := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (Finset.mem_filter.mp ha).2⟩
  have hCount := R.originalRosterGraphRecordBad_job_card_le marks pauli j _ (R.originalRosterLeafCopy_mem_jobBank j)
  have hBudget := R.cvqcPrivate14_originalRosterGraphLowBudget hDepth marks hMarks pauli j hLow
  exact (Finset.card_map E).symm.trans_lt ((Finset.card_le_card hMap).trans_lt (hCount.trans_lt hBudget))

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourComplementMass


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev cvqcPrivate17_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate17_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : cvqcPrivate17_Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev cvqcPrivate17_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate17_Letter := ZMod 2 × ZMod 2

private theorem cvqcPrivate17_graphTensor_mulVec {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (f : A → ℂ) (g : B → ℂ) (a : A) (b : B) :
    ((M ⊗ₖ N) *ᵥ (fun z : A × B => f z.1 * g z.2)) (a,b) = (M *ᵥ f) a * (N *ᵥ g) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact CCZ complement of one graph term, averaged over its
original unopened pad table, has the mixed reference on those same
wires. The original auxiliary matrix acts only on the same spectator
ket carried from the graph. -/
theorem originalRosterGraphCCZReference_average
    {v d : ℕ} {jobs : List PreparationTreeKind} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate17_Word (jobs[j].resourceRows v) → ℂ)
    (aux : Matrix S S ℂ) (η : S → ℂ) (G : Matrix O ((cvqcPrivate17_Rows v d jobs → Bool) × S) ℂ) :
    let B := cvqcPrivate17_CCZRows v d jobs → Bool
    let Pads := cvqcPrivate17_CCZRows v d jobs → cvqcPrivate17_Letter
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let E := originalRosterSelectedGraphSplit v d jobs S
    let u (z : B) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
    (Fintype.card Pads : ℝ)⁻¹ * (∑ p : Pads,
      refMass (liveReference Q (amplitudeDensity
        (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η)))
        (G.submatrix id E.symm)) =
      bornWeight u * refMass (liveReference (cvqcPrivate17_Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  intro B Pads Q E u
  have hFactor (p : Pads) :
      mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η =
        (mbqcTerminalRowPad p ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun z : B × S => u z.1 * (aux *ᵥ η) z.2) := by
    have hProduct (z : B × S) : originalRosterCCZGraphComplement columns η z = u z.1 * η z.2 := by
      simp only [u,originalRosterCCZGraphComplement,mul_one]
    rw [funext hProduct]
    funext ⟨a,b⟩
    change ((mbqcTerminalRowPad p ⊗ₖ aux) *ᵥ (fun z : B × S => u z.1 * η z.2)) (a,b) = _
    rw [cvqcPrivate17_graphTensor_mulVec,cvqcPrivate17_graphTensor_mulVec,Matrix.one_mulVec]
  simp only [hFactor]
  exact originalRosterSelectedGraphSplit_refMass_cczAverage (v := v) (d := d) (jobs := jobs) u (aux *ᵥ η) G

/-- The original nonnegative Four path budget remains bounded by the
same graph reference after averaging the unopened CCZ table. -/
theorem originalRosterGraphCCZReference_average_le
    {v d : ℕ} {jobs : List PreparationTreeKind} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate17_Word (jobs[j].resourceRows v) → ℂ)
    (aux : Matrix S S ℂ) (η : S → ℂ) (G : Matrix O ((cvqcPrivate17_Rows v d jobs → Bool) × S) ℂ)
    (weight : ℝ) (mass : (cvqcPrivate17_CCZRows v d jobs → cvqcPrivate17_Letter) → ℝ) :
    let B := cvqcPrivate17_CCZRows v d jobs → Bool
    let Pads := cvqcPrivate17_CCZRows v d jobs → cvqcPrivate17_Letter
    let Q := FourOriginalRosterWords d (originalRosterWidth jobs v) 0
    let E := originalRosterSelectedGraphSplit v d jobs S
    let u (z : B) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
    (∀ p : Pads, mass p ≤ weight *
      refMass (liveReference Q (amplitudeDensity
        (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η)))
        (G.submatrix id E.symm)) →
    (Fintype.card Pads : ℝ)⁻¹ * (∑ p : Pads, mass p) ≤
      weight * bornWeight u * refMass (liveReference (cvqcPrivate17_Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G := by
  intro B Pads Q E u hBound
  let M (p : Pads) := refMass (liveReference Q (amplitudeDensity
    (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η))) (G.submatrix id E.symm)
  have hMean : (Fintype.card Pads : ℝ)⁻¹ * ∑ p, M p =
      bornWeight u * refMass (liveReference (cvqcPrivate17_Rows v d jobs → Bool) (amplitudeDensity (aux *ᵥ η))) G :=
    originalRosterGraphCCZReference_average columns aux η G
  calc
    _ ≤ (Fintype.card Pads : ℝ)⁻¹ * ∑ p : Pads, weight * M p :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hBound p) (by positivity)
    _ = weight * ((Fintype.card Pads : ℝ)⁻¹ * ∑ p : Pads, M p) := by rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hMean,mul_assoc]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourUniformInput


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10300

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate18_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate18_Letter := ZMod 2 × ZMod 2
private abbrev cvqcPrivate18_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate18_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The original graph input to Four has the exact original Four pad
and the separately fixed unopened CCZ complement. The physical
rectangular operator retains all of its ciphertext coordinates. -/
theorem originalGraphFour_padFiberInput
    (css : ∀ i : cvqcPrivate18_FourJobs jobs, AddSubgroup (cvqcPrivate18_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate18_FourJobs jobs → ℂ)
    (p : cvqcPrivate18_Rows v d jobs → cvqcPrivate18_Letter)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate18_Word (jobs[j].resourceRows v) → ℂ)
    {S O : Type*} [Fintype S] [DecidableEq S] (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O ((cvqcPrivate18_Rows v d jobs → Bool) × S) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (i : cvqcPrivate18_FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    let E := originalRosterSelectedGraphSplit v d jobs S
    let book := originalRosterSelectedGraphPadSplit v d jobs p
    ∀ (F : FourOriginalRosterClear d width pattern css s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    book.1 = R.originalRosterLeafPads →
    G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => book.1 i l.val)
        (mbqcOriginalTerminalBankPauli book.2 aux *ᵥ originalRosterCCZGraphComplement columns η) := by
  intro width pattern E book F hColumns hKeys
  have hInput : G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => R.originalRosterLeafPads i l.val)
        (originalRosterCCZGraphComplement (originalRosterGraphPaddedColumns p columns) (aux *ᵥ η)) :=
    R.originalRosterSelectedGraphPadInput css s p columns η aux G F hColumns hKeys
  have hAux : mbqcOriginalTerminalBankPauli book.2 aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement (originalRosterGraphPaddedColumns p columns) (aux *ᵥ η) :=
    originalRosterCCZGraphComplement_selectedPads p aux columns η
  rw [hKeys,hAux]
  exact hInput

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourInputWeight


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate19_Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev cvqcPrivate19_Rows (v d : ℕ) (jobs : List PreparationTreeKind) := Σ a : cvqcPrivate19_Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate19_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate19_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate19_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : cvqcPrivate19_Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev cvqcPrivate19_Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate19_Word (jobs[j].resourceRows v) → ℂ

attribute [local irreducible] originalRosterCCZGraphComplement originalRosterGraphColumnVector

private theorem cvqcPrivate19_rosterWordProduct_weight {L A : Type*} [Fintype L] [Fintype A] [DecidableEq A]
    (width : L → ℕ) (rows : (Σ i, Fin (width i)) ≃ A) (columns : ∀ i, cvqcPrivate19_Word (width i) → ℂ) :
    bornWeight (fun z : A → Bool => ∏ i, columns i ((bitsEquiv _).symm (fun r => z (rows ⟨i,r⟩)))) =
      ∏ i, vectorWeight (columns i) := by
  let E : (A → Bool) ≃ (∀ i, cvqcPrivate19_Word (width i)) := (Equiv.arrowCongr rows.symm (Equiv.refl Bool)).trans
    ((Equiv.piCurry (fun i (_ : Fin (width i)) => Bool)).trans (Equiv.piCongrRight (fun i => (bitsEquiv (width i)).symm)))
  calc
    _ = ∑ q : ∀ i, cvqcPrivate19_Word (width i), ‖∏ i, columns i (q i)‖^2 := Fintype.sum_equiv E _ _ fun _ => rfl
    _ = _ := by
      simp only [norm_prod,← Finset.prod_pow,vectorWeight]
      exact (Fintype.prod_sum (fun i x => ‖columns i x‖^2)).symm

private theorem cvqcPrivate19_originalRosterCCZGraphComplement_weight {v d : ℕ} {jobs : List PreparationTreeKind}
    (columns : cvqcPrivate19_Columns v d jobs) :
    bornWeight (fun z : cvqcPrivate19_CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) =
      ∏ a : {l : cvqcPrivate19_Leaves d jobs // jobs[l.1] = .ccz}, vectorWeight (columns a.val.1 a.val.2) := by
  let L := {l : cvqcPrivate19_Leaves d jobs // jobs[l.1] = .ccz}
  let L' := {l : cvqcPrivate19_Leaves d jobs // ¬ jobs[l.1] ≠ .ccz}
  let W (l : cvqcPrivate19_Leaves d jobs) := Fin (jobs[l.1].resourceRows v)
  let E : L ≃ L' := Equiv.subtypeEquivProp (funext fun l => propext not_not.symm)
  let rows : (Σ a : L, W a.val) ≃ cvqcPrivate19_CCZRows v d jobs :=
    (Equiv.sigmaCongrLeft (β := fun a : L' => W a.val) E).trans
      (Equiv.subtypeSigmaEquiv W (fun l => ¬ jobs[l.1] ≠ .ccz)).symm
  have hRows (a : L) (r : W a.val) : rows ⟨a,r⟩ = ⟨⟨a.val,r⟩,not_not_intro a.property⟩ := rfl
  let width (l : L) := jobs[l.val.1].resourceRows v
  let col (l : L) : cvqcPrivate19_Word (width l) → ℂ := columns l.val.1 l.val.2
  let tensor (z : cvqcPrivate19_CCZRows v d jobs → Bool) := ∏ i : L, col i ((bitsEquiv _).symm (fun r => z (rows ⟨i,r⟩)))
  let physical (z : cvqcPrivate19_CCZRows v d jobs → Bool) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
  let mass := ∏ i : L, vectorWeight (col i)
  have hTensor (z : cvqcPrivate19_CCZRows v d jobs → Bool) : physical z = tensor z := by
    simp only [physical,originalRosterCCZGraphComplement,tensor,col,hRows,mul_one,width]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have hMass : bornWeight tensor = mass :=
    @cvqcPrivate19_rosterWordProduct_weight L (cvqcPrivate19_CCZRows v d jobs) inferInstance inferInstance inferInstance width rows col
  exact @Eq.trans ℝ (bornWeight physical) (bornWeight tensor) mass (congrArg bornWeight (funext hTensor)) hMass

/-- The unopened CCZ graph complement has the product of the original
selected CCZ leaf weights. -/
alias originalRosterCCZGraphComplement_mass := cvqcPrivate19_originalRosterCCZGraphComplement_weight

/-- The Four clear weight and the unopened CCZ clear weight account
for the full selected graph norm exactly, before any continuation or
uniform terminal pad is applied. -/
theorem originalRosterGraphFour_inputWeight {v d : ℕ} {jobs : List PreparationTreeKind}
    (V : ∀ i : cvqcPrivate19_FourJobs jobs, AddSubgroup (cvqcPrivate19_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate19_FourJobs jobs → ℂ)
    (columns : cvqcPrivate19_Columns v d jobs) :
    let pattern (j : cvqcPrivate19_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    F.weight * bornWeight (fun z : cvqcPrivate19_CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) =
      bornWeight (fun z : cvqcPrivate19_Rows v d jobs → Bool => originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())) := by
  intro pattern F hColumns
  let value (l : cvqcPrivate19_Leaves d jobs) := vectorWeight (columns l.1 l.2)
  let e := fourRosterLeafEquiv jobs d
  have hJob (i : cvqcPrivate19_FourJobs jobs) : (F i).weight = ∏ l : Fin (4^d), value (e ⟨i,l⟩).val := by
    unfold FourOriginalClearFrontier.weight
    rw [← (fourRosterInitialLive d i).symm.prod_comp]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hColumns]
    rfl
  have hFour : F.weight = ∏ l ∈ Finset.univ.filter (fun l : cvqcPrivate19_Leaves d jobs => jobs[l.1] ≠ .ccz), value l := by
    simp only [FourOriginalRosterClear.weight,hJob]
    rw [← Fintype.prod_sigma (fun t => value (e t).val),e.prod_comp (fun l => value l.val)]
    exact (Finset.prod_subtype _ (by simp) value).symm
  have hCCZ : bornWeight (fun z : cvqcPrivate19_CCZRows v d jobs → Bool => originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) =
      ∏ l ∈ Finset.univ.filter (fun l : cvqcPrivate19_Leaves d jobs => ¬ jobs[l.1] ≠ .ccz), value l :=
    (cvqcPrivate19_originalRosterCCZGraphComplement_weight (v := v) (d := d) (jobs := jobs) columns).trans
      ((Finset.prod_subtype _ (by simp) value).symm)
  have hGraph : bornWeight (fun z : cvqcPrivate19_Rows v d jobs → Bool => originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())) =
      ∏ l, value l := by
    let width (l : cvqcPrivate19_Leaves d jobs) := jobs[l.1].resourceRows v
    let col (l : cvqcPrivate19_Leaves d jobs) : cvqcPrivate19_Word (width l) → ℂ := columns l.1 l.2
    let tensor (z : cvqcPrivate19_Rows v d jobs → Bool) := ∏ l, col l ((bitsEquiv _).symm (fun r => z ⟨l,r⟩))
    let physical (z : cvqcPrivate19_Rows v d jobs → Bool) := originalRosterGraphColumnVector columns (fun _ : Unit => 1) (z,())
    let mass := ∏ l, value l
    have hTensor (z : cvqcPrivate19_Rows v d jobs → Bool) : physical z = tensor z := by
      simp only [physical,originalRosterGraphColumnVector,mbqcOriginalTerminalLeafProduct,id_eq,mul_one,tensor,col,width]
    have hMass : bornWeight tensor = mass :=
      @cvqcPrivate19_rosterWordProduct_weight (cvqcPrivate19_Leaves d jobs) (cvqcPrivate19_Rows v d jobs) inferInstance inferInstance inferInstance width (Equiv.refl _) col
    exact @Eq.trans ℝ (bornWeight physical) (bornWeight tensor) mass (congrArg bornWeight (funext hTensor)) hMass
  rw [hFour,hCCZ,hGraph,Finset.prod_filter_mul_prod_filter_not]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourRosterWitness


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys
attribute [local irreducible] protocolPreparationJobs protocolPreparationRunTapes protocolPrivatePermutation

/-- The physical leaf-to-row chart is fixed by the original roster
tapes. The actual terminal records change the keys stored on those
rows. -/
theorem FourRosterReplay.originalRosterTerminalByLeaf_eq_of_recordedKeys
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes left right : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes left)
    (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes right) :
    R.originalRosterTerminalByLeaf = Q.originalRosterTerminalByLeaf := by
  apply Function.Embedding.ext
  intro a
  rfl

/-- The original roster recovered from the accepted front has exactly
the selected graph pad table on its own authenticated leaf addresses.
The private post-source tape and the full original front records are
the ones used by the subsequent Four and CCZ controllers. -/
theorem protocolNativeOriginalGraph_recordedRoster
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (before tail : Transcript) (log : RSPAttemptLog)
    {referenceKeys : List Str} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary reference
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let coin := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let history := before++tail
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape history p
    let pads := originalGraphBinaryPads plans
      (rspMBQCKeyList log (mbqcPlanVertices plans) (mbqcKeyTape tape coin (mbqcPlanVertices plans)))
      (mbqcMaskTape tape coin (mbqcPlanVertices plans)) front x tail
    let Roster (keys : List Str) :=
      FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n start
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys
    ∀ (R₀ : Roster referenceKeys),
      tape.drop boundary = reference.drop boundary →
      history.length = front.rounds x →
      (front.output (front.view x tape history)).isSome = true →
      before.length = start →
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape (before.map fun row => row.2.take (V.msgBound x)) = log →
      (∀ j : Fin plans.length, 0 < plans[j].shape.columns) →
      ∃ R : Roster recorded, R.originalRosterSelectedGraphPadTable = pads ∘ R₀.originalRosterTerminalByLeaf := by
  intro x μ v d bits boundary π jobs tapes plans p N start coin history recorded pads Roster
    R₀ hSuffix hLength hAccept hStart hLog hColumns
  have hRoster : Nonempty (Roster recorded) := (FourRosterReplay.of_accepted_front_at_sharedSuffix hFront hAuth hLayout
    hCap hFrontCap hContext lam C tape reference history hSuffix hLength hAccept).1
  let R := Classical.choice hRoster
  refine ⟨R,?_⟩
  have hPlanReference : protocolRosterPlansFromTape lam C boundary reference = plans := by
    unfold plans π tapes protocolRosterPlansFromTape protocolPrivatePermutation
    rfl
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).trans hPlanReference
  let serialize (list : List MBQCCopyPlan) : Prop :=
    let m := mbqcPlanVertices list
    let pad := originalGraphBinaryPads list (rspMBQCKeyList log m (mbqcKeyTape tape coin m))
      (mbqcMaskTape tape coin m) front x tail
    ∀ (j : Fin list.length) (r : Fin list[j].shape.rows), 0 < list[j].shape.columns →
      recorded.getD (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start list) j.val r.val) [] =
        [decide ((pad ⟨j,r⟩).1 = 1),decide ((pad ⟨j,r⟩).2 = 1)]
  have hActual : serialize (protocolRosterPlansFromTape lam C boundary tape) :=
    protocolCCZRecordedKeys_originalGraphRow S front V lam C boundary tape p before tail log
      (hCap.trans hFrontCap) hStart hLog
  have hAll : serialize plans := hPlans ▸ hActual
  have hEmbedding := R.originalRosterTerminalByLeaf_eq_of_recordedKeys R₀
  rw [← hEmbedding]
  exact R.originalRosterSelectedGraphPadTable_recorded pads (fun j r => hAll j r (hColumns j))

end

end QSampVerif.HNTest.NativeMeasurement

end


