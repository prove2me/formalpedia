-- Prove2me | Definitions.hex_56.hex_a5.Def_CVQC_GraphState_9fc9e224e6
-- name    : CVQC_GraphState_9fc9e224e6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:33:25.680053+00:00
-- url     : https://prove2.me/theorems/56a5a6f4-26cc-51d3-9a3e-a39a27e774ad
-- title:
--   Original Ranked Graph Canonical Side
-- statement:
--   - **Original Ranked Graph Canonical Side.** The physical marked slots of the exact original source book coincide with its ranked Fourier square chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalSide](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalSide.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalSide.lean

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

import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_d4.hex_da.Def_CVQC_GraphState_94d82c45bb
import Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14



set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

noncomputable section

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Source (P : Prover) (r : ℕ) (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

private theorem sourceFourierSide_sameSlots {R : Type*} {n : ℕ} {plans : List MBQCCopyPlan}
    (eq₁ co₁ eq₂ co₂ : Finset (Fin (mbqcPlanVertices plans))) (he : eq₁ = eq₂) (hz : co₁ = co₂)
    (K : Labels eq₁.card co₁.card → Matrix (Qubits n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (L : Labels eq₂.card co₂.card → Matrix (Qubits n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans R 0 → ℂ) (hClear : ψ = φ)
    (letter : Labels eq₁.card co₁.card ≃ Labels eq₂.card co₂.card)
    (hWord : ∀ key : MBQCOriginalRosterKeys plans 0,
      mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans eq₂)
        (mbqcOriginalGraphMarkedEmbedding plans co₂) key =
      letter (mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans eq₁)
        (mbqcOriginalGraphMarkedEmbedding plans co₁) key))
    (hCipher : ∀ ν, K ν = L (letter ν)) (ν : Labels eq₁.card co₁.card) :
    mbqcOriginalRosterSourceFourierSide (mbqcOriginalGraphMarkedEmbedding plans eq₁)
      (mbqcOriginalGraphMarkedEmbedding plans co₁) K ψ ν =
    mbqcOriginalRosterSourceFourierSide (mbqcOriginalGraphMarkedEmbedding plans eq₂)
      (mbqcOriginalGraphMarkedEmbedding plans co₂) L φ (letter ν) := by
  subst eq₂
  subst co₂
  let e := mbqcOriginalGraphMarkedEmbedding plans eq₁
  let z := mbqcOriginalGraphMarkedEmbedding plans co₁
  have hLetter (ν : Labels eq₁.card co₁.card) : letter ν = ν := by
    obtain ⟨key,h⟩ := mbqcOriginalRosterSourceDescriptions_surjective e z ν
    rw [← h]
    exact (hWord key).symm
  have hK : K = L := funext fun a => (hCipher a).trans (congrArg L (hLetter a))
  change mbqcOriginalRosterSourceFourierSide e z K ψ ν = mbqcOriginalRosterSourceFourierSide e z L φ (letter ν)
  rw [hK,hClear,hLetter]

/-- The physical marked slots of the exact original source book
coincide with its ranked Fourier square chart. -/
theorem originalGraphCanonicalRecordedSlots_eq {K r : ℕ}
    (hK : K = r*r) (T : Finset (Fin K)) (profile : Fin T.card → Bool)
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ r*r)
    (square actual : Finset (Fin (r*r))) (hSquare : square = T.map (finCongr hK).toEmbedding)
    (hActual : actual = square) (modes : List RSPComputationMode)
    (hProfile : originalGraphMarkedModeProfile T modes = profile) :
    let whereAt := originalGraphProfileOnSquare hK T profile
    let mode (j : Fin (mbqcPlanVertices plans)) := decide (modes.getD j.val .computational = .computational)
    let charged := mbqcOriginalActiveMarkedSlots plans fit actual
    originalGraphSourceEquator plans fit square whereAt = charged.filter (fun j => mode j = false) ∧
      originalGraphSourceComp plans fit square whereAt = charged.filter (fun j => mode j = true) := by
  subst actual
  intro whereAt mode charged
  have hMode (j : Fin (mbqcPlanVertices plans)) (hj : j ∈ charged) :
      (whereAt (j.castLE fit) ↔ mode j = false) ∧
      (¬ whereAt (j.castLE fit) ↔ mode j = true) := by
    have hm := originalGraphProfileOnSquare_mode hK T square hSquare profile modes hProfile (j.castLE fit)
      (Finset.mem_filter.mp hj).2
    change whereAt (j.castLE fit) ↔ modes.getD j.val .computational = .equatorial at hm
    rw [hm]
    unfold mode
    cases modes.getD j.val .computational <;> simp
  constructor
  · unfold originalGraphSourceEquator
    exact Finset.filter_congr fun j hj => (hMode j hj).1
  · unfold originalGraphSourceComp
    exact Finset.filter_congr fun j hj => (hMode j hj).2

/-- Installing a private book preserves the original physical marked
positions through the attempt count and width casts. -/
theorem nativeSourcePristineGraphRawCell_originalBook_markedPositions {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalMarkedPositions = cell.originalMarkedPositions := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

/-- On an original private roster, the guarded source Fourier arm
is the literal frame reader's arm on its own ordered letter chart.
The complete physical clear column and the Bell-responded rectangle
agree on that chart. -/
theorem originalGraphCanonicalRecordedSide_matches {S : Type*} [Fintype S] {P : Prover} {r : ℕ} [NeZero r]
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ r*r)
    (marks : Finset (Fin (r*r))) (mode : Fin (r*r) → Prop)
    (H H' : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (η ψ' : Ref r (mbqcPlanVertices plans) S → ℂ)
    (ψ : Qubits (mbqcPlanVertices plans) → ℂ)
    (K : OriginalGraphSourceLabels plans fit marks mode → Source P r S)
    (allow : OriginalGraphSourceLabels plans fit marks mode → Prop)
    (e z : Finset (Fin (mbqcPlanVertices plans)))
    (he : originalGraphSourceEquator plans fit marks mode = e)
    (hz : originalGraphSourceComp plans fit marks mode = z)
    (L : Labels e.card z.card → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans (Ref r (mbqcPlanVertices plans) S) 0) ℂ)
    (admit : Labels e.card z.card → Prop)
    (letter : OriginalGraphSourceLabels plans fit marks mode ≃ Labels e.card z.card) :
    let Book := protocolPreparationFrontSetup source b lam C suffixCap plans
    let E := mbqcOriginalRosterInputEquiv plans (Ref r (mbqcPlanVertices plans) S)
    let equator := mbqcOriginalGraphMarkedEmbedding plans e
    let comp := mbqcOriginalGraphMarkedEmbedding plans z
    let Φ (w : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
      (computationSiteLabel ((Book.modes.getD j.val .computational).axis 0) false).unpadded (w j)
    (∀ key : Fin (mbqcPlanVertices plans) → Key,
      mbqcOriginalRosterSourceDescriptions equator comp ((mbqcOriginalRosterInputKeysEquiv plans).symm key) =
        letter (originalGraphSourceWord plans fit marks mode key)) →
    (∀ w, Φ (E w).1 * η (E w).2 = ψ (E w).1 * ψ' (E w).2) →
    (∀ ν, (if allow ν then H * protocolNativeGraphSourceEntryCipher plans fit conjugate pauli count bound (K ν) else 0) =
      if admit (letter ν) then H' * L (letter ν) else 0) →
    ∀ ν, originalGraphCanonicalRecordedSide (P := P) source b lam C suffixCap plans fit marks mode H conjugate pauli count bound
      η K allow ν =
      mbqcOriginalRosterSourceFourierSide equator comp (fun a => if admit a then H' * L a else 0)
        (fun w => ψ (E w).1 * ψ' (E w).2) (letter ν) := by
  intro Book E equator comp Φ hDescription hClear hCipher ν
  let eq := originalGraphSourceEquator plans fit marks mode
  let co := originalGraphSourceComp plans fit marks mode
  let left a := if allow a then H * protocolNativeGraphSourceEntryCipher plans fit conjugate pauli count bound (K a) else 0
  let right a := if admit a then H' * L a else 0
  change mbqcOriginalRosterSourceFourierSide (mbqcOriginalGraphMarkedEmbedding plans eq)
    (mbqcOriginalGraphMarkedEmbedding plans co) left (fun w => Φ (E w).1 * η (E w).2) ν = _
  refine sourceFourierSide_sameSlots eq co e z he hz left right _ _ (funext hClear) letter ?_ hCipher ν
  intro key
  simpa only [originalGraphSourceWord,Equiv.symm_apply_apply] using hDescription (mbqcOriginalRosterInputKeysEquiv plans key)

end

end QSampVerif.HNTest.NativeMeasurement


