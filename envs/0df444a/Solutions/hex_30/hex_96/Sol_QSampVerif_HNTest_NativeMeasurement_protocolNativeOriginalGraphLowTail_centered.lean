-- Prove2me | solution 1 for QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalGraphLowTail_centered
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-19T13:47:14.419303+00:00
-- url     : https://prove2.me/submissions/b28588d5-c7f5-4d63-a66a-0bc99cef4cd3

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

import Theorems.hex_37.hex_a1.Thm_QSampVerif_HNTest_NativeMeasurement_originalRankedGraphVisibleRows_centered
import Definitions.hex_4d.hex_49.Def_CVQC_GraphState_4f17062342
import Definitions.hex_b4.hex_22.Def_CVQC_GraphState_d34638edfd

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 14300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection RealCompilerLayout
open FourRosterReplay TriorthogonalCCZ TrapCode
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S

private abbrev FourRef (lam : ℕ) (C : TargetCircuit) :=
  (OriginalRosterCCZRows (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) (protocolPreparationJobs lam C) → Bool) × Unit
theorem solution
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    {beforeCCZ : ClassicalVerifier} {bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (lam : ℕ) (C : TargetCircuit) (hv : 1 ≤ TargetOriginalCodeLevel lam C)
    (hFourAv : ∀ (P : Prover) tape, ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep
      (Ref := FourRef lam C) suffix offset physicalBase pubFamily lam C P tape)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (TargetOriginalCodeLevel lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (TargetOriginalCodeLevel lam C) ≤ protocolFourReportSlots lam C)
    (hDepth : 0 < TargetOriginalTreeDepth lam C)
    (hStartSpec : ∀ prover tape, ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b)
      (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := V) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := pubFamily) (split := split) (tracks := tracks) lam C prover tape slots hDepth)
    (hAcceptFront : ∀ tape τ, (V.output (V.view (commonInput lam C) tape τ)).isSome = true →
      (front.output (front.view (commonInput lam C) tape (τ.take (front.rounds (commonInput lam C))))).isSome = true)
    (hAcceptPrior : ∀ tape τ, (V.output (V.view (commonInput lam C) tape τ)).isSome = true →
      (prior.output (prior.view (commonInput lam C) tape (τ.take (prior.rounds (commonInput lam C))))).isSome = true)
    (hStartClock : prior.rounds (commonInput lam C) = beforeCCZ.rounds (commonInput lam C)+protocolCCZDistillationRounds lam C)
    (hNextPrior : ∀ tape (tr : Transcript), tr.length < prior.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = prior.next (prior.view (commonInput lam C) tape tr))
    (hPriorClock : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C)
    (hTargetClock : V.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    {targetContext targetSeed : Str → Str}
    (spec : OriginalForestActualRuntime (Vfy := V) (prior := prior) (Pprep := Pprep)
      (context := targetContext) (seed := targetSeed) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C)) :
    ProtocolNativeOriginalGraphLowTailSpec (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := pubFamily) hLayout lam C := by
  delta ProtocolNativeOriginalGraphLowTailSpec
  intro x μ boundary tapeAt plansAt A O target lowError prover workspace _ _ p cap start r m _ master raw sourceCells place fit
    square hMarkBound whereAt bell majority sourcePauli count bound η leftFrame rightFrame L R ν ω left right
    hSelectedRows hLeft hRight hLeftCharge hRightCharge hRosterObserver below
  let cells (k : OriginalRankedGraphCoins lam C) : OriginalRankedGraphPairCell master A O (plansAt k) :=
    {sourceCells k with selected := protocolNativeOriginalGraph_selectedRows hLayout pubFamily b suffix lam C (tapeAt k)}
  have hCells : cells = sourceCells := by
    funext k
    exact congrArg (fun selected => {sourceCells k with selected := selected}) (hSelectedRows k).symm
  refine (congrArg (fun table : ∀ k, OriginalRankedGraphPairCell master A O (plansAt k) =>
    originalRankedGraphPositiveForestBound master raw plansAt table leftFrame rightFrame η target lowError
      (mbqcTouchedCopies p square)) hCells).mp ?_
  let Hidden := OriginalRankedGraphPhysicalHidden lam C
  let _ : Fintype Hidden := by unfold Hidden; infer_instance
  let E : OriginalRankedGraphCoins lam C ≃ OriginalRankedGraphCodeOrderBackground lam C × Hidden :=
    originalRankedGraphPhysicalCodeOrderFiber lam C
  let Row := Σ j : Fin p.length, Fin p[j].shape.rows
  let touched := mbqcTouchedCopies p square
  have hLowError : 0 ≤ lowError := nativeFactorizableError_nonneg 0 _ _ _
  refine originalRankedGraphPositiveForestBound_of_fibers master raw plansAt cells leftFrame rightFrame
    η target lowError hLowError touched E ?_
  intro background
  let roster (h : Hidden) := E.symm (background,h)
  let anchor : Hidden := (Equiv.refl _,fun _ => false,fun _ => false)
  let first := roster anchor
  let selectedMaster : A ↪ Row := (cells first).selected.trans
    (mbqcOriginalRosterGeometryRows (cells first).geometry).symm.toEmbedding
  have hBackground (h : Hidden) : (E (roster h)).1 = background :=
    congrArg Prod.fst (E.apply_symm_apply (background,h))
  have hSelected (h : Hidden) (j : A) :
      mbqcOriginalRosterGeometryRows (cells (roster h)).geometry (selectedMaster j) =
        (cells (roster h)).selected j := by
    have hPull := mbqcOriginalRosterGeometryRows_pullback (cells first).geometry (cells (roster h)).geometry
      ((cells first).selected j)
    have hPhysical := protocolNativeOriginalGraph_selectedRows_codeOrderFiber hLayout pubFamily b suffix
      lam C first (roster h) ((hBackground anchor).trans (hBackground h).symm) j
    exact hPull.trans hPhysical
  refine originalRankedGraphPositiveForestBound_of_hiddenCipherSlices master raw (fun h : Hidden => plansAt (roster h))
    (fun h : Hidden => cells (roster h)) selectedMaster hSelected leftFrame rightFrame η
    target lowError touched ?_
  intro phase M discardedCipher
  let _ : DecidableEq A := Classical.decEq _
  let replay (h : Hidden) := protocolNativeOriginalGraph_geometryRoster hLayout pubFamily b suffix lam C (tapeAt (roster h))
  let record (h : Hidden) := (master.onPath raw.1 raw.2.1 raw.2.2).transport (cells (roster h)).geometry
  have hLowActual (h : Hidden) (j : Fin (protocolPreparationJobs lam C).length) := by
    have cmp := (replay h).originalRosterGraphHighEvent_contiguousMaster master
      (by with_unfolding_all exact (cells (roster h)).geometry) raw j square (μ^3)
    exact cmp.trans (show originalRankedGraphMasterHigh master lam C j square (μ^3) raw = false from
      below j)
  let rawRecord := master.onPath raw.1 raw.2.1 raw.2.2
  let D := MBQCOriginalDecodedWords rawRecord.width 0 rawRecord.count
  let word (h : Hidden) (d : D) := cast (rawRecord.decodedWords_geometry (cells (roster h)).geometry) d
  let strictPass (h : Hidden) (d : D) := mbqcOriginalDecodedWordsPass (record h).width (record h).accepts 0 (record h).count (word h d)
  let strict (h : Hidden) := mbqcOriginalStrictRecordEquiv (record h).width (record h).accepts 0 (record h).count
  let pairPass (h : Hidden) := (record h).pairedClearPass (cells (roster h)).columns
    (cells (roster h)).left (cells (roster h)).right leftFrame rightFrame η
  have hCleanActual (h : Hidden) (wordMaster : D)
      (hd : strictPass h wordMaster) (hk : pairPass h ((strict h).symm ⟨word h wordMaster,hd⟩)) := by
    let k := roster h
    let cell := cells k
    have cleaned := protocolOriginalRankedGraphCleanReplay hLayout pubFamily b suffix lam C (tapeAt k)
      (P := prover) (S := workspace) (p := p) (r := r) (m := m) (cap := cap) (start := start) hv
    have done := cleaned cell.geometry (place k) fit square whereAt bell majority sourcePauli count bound η
      (L k) (R k) (ν k) (ω k) (record h) cell.columns leftFrame rightFrame phase (word h wordMaster) hd
    have hl : cell.left = _ := hLeft k
    have hr : cell.right = _ := hRight k
    rw [← hl,← hr] at done
    exact done hk
  let copies (h : Hidden) := mbqcOriginalRosterGeometryCopies (cells (roster h)).geometry
  let rows (h : Hidden) := mbqcOriginalRosterGeometryRows (cells (roster h)).geometry
  let cipher (h : Hidden) := (Equiv.arrowCongr (rows h) (Equiv.refl Bool)).symm
  let discard (h : Hidden) := mbqcOriginalTerminalDiscardedWordsEquiv (rows h) selectedMaster (cells (roster h)).selected (hSelected h)
  let ua (h : Hidden) := copywisePolarizedVector touched
    (fun i => (record h).copyVector (cells (roster h)).columns leftFrame (cells (roster h)).left (copies h i))
    (fun i => (record h).copyVector (cells (roster h)).columns rightFrame (cells (roster h)).right (copies h i)) phase
  have hCommonCipher (h : Hidden) :
      M.submatrix id (cipher h ∘ mbqcOriginalTerminalMergedWord (cells (roster h)).selected (discard h discardedCipher)) =
        M.submatrix id (mbqcOriginalTerminalMergedWord selectedMaster discardedCipher) := by
    exact (mbqcOriginalTerminalCipherSlice_transport (rows h) selectedMaster (cells (roster h)).selected (hSelected h)
      id M discardedCipher).symm
  let Drop := {x : Row // x ∉ Set.range selectedMaster}
  let _ : Fintype Drop := Fintype.ofFinite _
  let _ : DecidableEq Drop := Classical.decEq _
  let AM := Drop → Bool
  let Fine := D × AM
  let g (h : Hidden) := M.submatrix id (cipher h ∘ mbqcOriginalTerminalMergedWord (cells (roster h)).selected (discard h discardedCipher))
  let G (h : Hidden) := (g h).submatrix id (Prod.fst : ((A → Bool) × Unit) → (A → Bool))
  let product (h : Hidden) (w : Fine) := (replay h).originalRosterGraphGatedSliceProduct (record h) (copies h) (ua h)
    (word h w.1) (discard h w.2)
  let fault (h : Hidden) := (replay h).originalRosterGraphCCZFault square (record h).pauli
  let fourFault (h : Hidden) := (replay h).originalRosterGraphFourFault square (record h).pauli
  let out (h : Hidden) (w : Fine) := ((record h).recordedTensorGatedSlice (copies h) (cells (roster h)).selected (cipher h)
    (pairPass h) ((cells (roster h)).guardedObserver raw) (ua h) M (word h w.1) (discard h w.2) (discard h discardedCipher)).1
  let mass (h : Hidden) (w : Fine) := (record h).recordedTensorGatedClearMass (copies h) (cells (roster h)).selected
    (pairPass h) (ua h) (word h w.1) (discard h w.2)
  let bits := protocolCoinPrecision μ
  let setup (h : Hidden) := protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix x).length (plansAt (roster h))
  let actualRounds (h : Hidden) := 2*rspAttemptCount (setup h).calibration (setup h).modes.length (setup h).defect+1
  have hPhysicalFour (h : Hidden) (w : Fine) :
      OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior)
        (Vfy := V) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := pubFamily) (split := split)
        (tracks := tracks) lam C prover bank retained offset (tapeAt (roster h)) slots hDepth bits (physicalBase x).length
        (actualRounds h) ((cells (roster h)).guardedObserver raw) (product h w).1 (fault h) (fourFault h) (product h w).2
        (G h) (mass h w) (out h w) := by
    let keys := List.replicate (((mbqcVerifierCopies 0 0 (actualRounds h) (plansAt (roster h))).map MBQCVerifierCopy.terminalRounds).sum) ([] : Str)
    exact protocolNativeOriginalGraph_gatedSlice_weightedStartSum (S := S) (b := b)
      (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := V) (Pprep := Pprep) (suffix := suffix)
      (offset := offset) (physicalBase := physicalBase) (family := pubFamily) (Ref := Ref r m workspace) (Q := Row → Bool)
      (J := Fin p.length) (base := (physicalBase x).length) (ambient := (Pprep lam C).n) (sourceRounds := actualRounds h)
      (gates := protocolFourGateSlots lam C) (reports := protocolFourReportSlots lam C) (bits := bits) (K := r*r)
      (cap := cap) (start := start) (keys := keys) lam C prover (tapeAt (roster h)) slots hDepth (hStartSpec prover _)
      (hFourAv prover _) hPriorClock hTargetClock hAcceptFront hAcceptPrior hStartClock hNextPrior
      ((cells (roster h)).guardedObserver raw) (hRosterObserver (roster h)) (replay h)
      (record h) (copies h) (cipher h) (pairPass h) (ua h) M (word h w.1) (discard h w.2) (discard h discardedCipher)
      square hMarkBound (hLowActual h) (fun hd hk leaf hbad => hCleanActual h w.1 hd hk (discard h w.2) leaf hbad)
  have hBook (h : Hidden) (w : Fine) :
      OriginalGraphFourVisibleSourceSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior)
        (Vfy := V) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := pubFamily) (split := split)
        (tracks := tracks) lam C prover bank retained offset (tapeAt (roster h)) slots hDepth bits (physicalBase x).length
        (actualRounds h) ((cells (roster h)).guardedObserver raw) (product h w).1 (fault h) (fourFault h) (product h w).2
        (G h) (mass h w) (out h w) :=
    originalGraphActualFourStartSum_visibleRows lam C prover bank retained offset (tapeAt (roster h)) slots hDepth bits
      (physicalBase x).length (actualRounds h) ((cells (roster h)).guardedObserver raw) (product h w).1
      (fault h) (fourFault h) (product h w).2 (G h) (mass h w) (out h w) (hPhysicalFour h w)
  unfold OriginalGraphFourVisibleSourceSpec at hBook
  choose starts hStarts hRead using hBook
  let Vid := OriginalGraphFourVisibleRow front lam C prover
  let read (j : Vid) (h : Hidden) (d : D) (a : AM) : O → ℂ :=
    (starts h (d,a) j).elim 0 (fun F => (F.weight : ℂ) • F.read hDepth)
  have hSplit (h : Hidden) (d : D) (a : AM) : out h (d,a) = ∑ j : Vid, read j h d a := hRead h (d,a)
  let Code := Equiv.Perm (Positions (TargetOriginalCodeLevel lam C))
  let refKey (π : Code) : Hidden := (π,fun _ => false,fun _ => false)
  let graphCell (h : Hidden) := cells (roster h)
  let jobList := protocolPreparationJobs lam C
  let pristineCode (h : Hidden) := protocolPrivatePermutation lam C boundary (tapeAt (roster h))
  let pristineTapes (h : Hidden) := protocolPreparationRunTapes lam C boundary (tapeAt (roster h))
  let physicalPlans (h : Hidden) := preparationRosterPlans (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C)
    bits (pristineCode h) jobList (pristineTapes h)
  let chart (h : Hidden) : p.map MBQCCopyPlan.dimensions = (physicalPlans h).map MBQCCopyPlan.dimensions :=
    (graphCell h).geometry
  let leftOn (h : Hidden) : MBQCOriginalRosterCoherentSide prover.n (physicalPlans h) (Ref r m workspace) 0 := (graphCell h).left
  let rightOn (h : Hidden) : MBQCOriginalRosterCoherentSide prover.n (physicalPlans h) (Ref r m workspace) 0 := (graphCell h).right
  let fitOn (h : Hidden) (i : Fin (physicalPlans h).length) : 0 < (physicalPlans h)[i].shape.columns :=
    (graphCell h).columns i
  have hSelectedReplay (h : Hidden) (a : A) :
      mbqcOriginalRosterGeometryRows (chart h) (selectedMaster a) = (replay h).originalRosterTerminalByLeaf a := hSelected h a
  have hCodeWord (h : Hidden) :
      protocolPrivatePermutation lam C boundary (tapeAt (roster h)) = flatTrapPermutation h.1 := by
    have hc := (originalRankedGraphPhysicalCodeOrderFiber_pristine lam C boundary (roster h)).1
    have hh : (E (roster h)).2.1 = h.1 := congrArg (fun q => q.2.1) (E.apply_symm_apply (background,h))
    exact hc.trans (congrArg flatTrapPermutation hh)
  have hCodeSame (h : Hidden) :
      protocolPrivatePermutation lam C boundary (tapeAt (roster (refKey h.1))) =
        protocolPrivatePermutation lam C boundary (tapeAt (roster h)) :=
    (hCodeWord (refKey h.1)).trans (hCodeWord h).symm
  have hSelectSame (h : Hidden) (j : Fin jobList.length) :
      ((replay (refKey h.1)).originalRosterJobLeaves j).selected =
        ((replay h).originalRosterJobLeaves j).selected :=
    congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C boundary (roster (refKey h.1))
      (roster h) ((hBackground (refKey h.1)).trans (hBackground h).symm) j)
  let KeepCCZ (π : Code) := {i : Fin p.length // copies (refKey π) i ∈ (replay (refKey π)).originalRosterGraphCCZCopies}
  let H (π : Code) :=
    (i : KeepCCZ π) → (record (refKey π)).GraphCopyClearLabel
      (replay (refKey π)).originalRosterTerminalByLeaf (copies (refKey π) i.val)
  let _ (π : Code) : Fintype (H π) := by unfold H KeepCCZ; infer_instance
  let tag (h : Hidden) (w : Fine) : H h.1 :=
    originalRankedGraphCCZCommonLabel hLayout pubFamily b suffix lam C (tapeAt (roster (refKey h.1))) (tapeAt (roster h))
      rawRecord (chart (refKey h.1)) (chart h) selectedMaster (hSelected (refKey h.1)) (hSelected h)
      (word h w.1) (discard h w.2)
  let envelope (π : Code) (z : H π) :=
    (replay (refKey π)).originalRosterGraphCCZBudget (record (refKey π)) (copies (refKey π)) (ua (refKey π)) z
  have hEnvelope (π : Code) : (∀ z, 0 ≤ envelope π z) ∧ ∑ z, envelope π z ≤ 1 :=
    (replay (refKey π)).originalRosterGraphCCZBudget_nonneg_sum_le (record (refKey π)) (copies (refKey π)) (ua (refKey π))
      ((record (refKey π)).polarizedRecordedCopyVector_norm_le (copies (refKey π)) (graphCell (refKey π)).columns
        (graphCell (refKey π)).left (graphCell (refKey π)).right leftFrame rightFrame touched phase)
  have hMass (h : Hidden) (w : Fine) : 0 ≤ mass h w :=
    (record h).recordedTensorGatedClearMass_nonneg (copies h) (graphCell h).selected
      (pairPass h) (ua h) (word h w.1) (discard h w.2)
  have hFineCap (h : Hidden) (z : H h.1) :
      (∑ w : Fine, @ite ℝ (tag h w = z) (Classical.propDecidable _) (mass h w) 0) ≤ envelope h.1 z := by
    let g := refKey h.1
    let Decode := MBQCOriginalDecodedWords (record h).width 0 (record h).count
    let AD := {i // i ∉ Set.range (graphCell h).selected}
    let _ : Fintype AD := Fintype.ofFinite _
    let _ : DecidableEq AD := Classical.decEq _
    let Discard := AD → Bool
    let de : D ≃ Decode := Equiv.cast (rawRecord.decodedWords_geometry (chart h))
    let ce : AM ≃ Discard := discard h
    let item (d : Decode) (a : Discard) :=
      let tagged := originalRankedGraphCCZCommonLabel hLayout pubFamily b suffix lam C (tapeAt (roster g)) (tapeAt (roster h))
        rawRecord (chart g) (chart h) selectedMaster (hSelected g) (hSelected h) d a
      @ite ℝ (tagged = z) (Classical.propDecidable _)
        ((record h).recordedTensorGatedClearMass (copies h) (graphCell h).selected (pairPass h) (ua h) d a) 0
    have hB := originalRankedGraphCCZBudget_onCommonChart hLayout pubFamily b suffix lam C
      (tapeAt (roster g)) (tapeAt (roster h)) rawRecord (chart g) (chart h) selectedMaster (hSelected g) (hSelected h)
      (hCodeSame h) (hSelectSame h) (fitOn g) (fitOn h) (leftOn g) (rightOn g) (leftOn h) (rightOn h) left right
      (hLeftCharge (roster g)) (hLeftCharge (roster h)) (hRightCharge (roster g)) (hRightCharge (roster h))
      leftFrame rightFrame touched phase (pairPass h) z
    have hreindex : (∑ w : Fine, @ite ℝ (tag h w = z) (Classical.propDecidable _) (mass h w) 0) = ∑ d : Decode, ∑ a : Discard, item d a := by
      let f (w : Fine) := @ite ℝ (tag h w = z) (Classical.propDecidable _) (mass h w) 0
      calc
        _ = ∑ d : D, ∑ a : AM, f (d,a) := Fintype.sum_prod_type f
        _ = ∑ d : D, ∑ a : Discard, item (de d) a := by
          refine Finset.sum_congr rfl fun d _ => ?_
          calc
            _ = ∑ a : AM, item (de d) (ce a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hi : item (de d) (ce a) =
                  @ite ℝ (tag h (d,a) = z) (Classical.propDecidable _) (mass h (d,a)) 0 := rfl
              by_cases he : tag h (d,a) = z
              · exact (if_pos he).trans ((hi.trans (if_pos he)).symm)
              · exact (if_neg he).trans ((hi.trans (if_neg he)).symm)
            _ = _ := ce.sum_comp (item (de d))
        _ = _ := de.sum_comp (fun d => ∑ a : Discard, item d a)
    have hBudget : (∑ d : Decode, ∑ a : Discard, item d a) ≤ envelope h.1 z := by
      refine (le_of_eq ?_).trans (hB.trans_eq ?_)
      · refine Finset.sum_congr (by ext d; exact ⟨fun _ => @Finset.mem_univ _ _ d, fun _ => @Finset.mem_univ _ _ d⟩) fun d _ => ?_
        refine Finset.sum_congr (by ext a; exact ⟨fun _ => @Finset.mem_univ _ _ a, fun _ => @Finset.mem_univ _ _ a⟩) fun a _ => ?_
        let tagged := originalRankedGraphCCZCommonLabel hLayout pubFamily b suffix lam C (tapeAt (roster g)) (tapeAt (roster h))
          rawRecord (chart g) (chart h) selectedMaster (hSelected g) (hSelected h) d a
        by_cases he : tagged = z
        · exact (if_pos he).trans (if_pos he).symm
        · exact (if_neg he).trans (if_neg he).symm
      · rfl
    exact hreindex.le.trans hBudget
  let RefPair (π : Code) := MBQCOriginalDecodedWords (record (refKey π)).width 0 (record (refKey π)).count ×
    ({i // i ∉ Set.range (graphCell (refKey π)).selected} → Bool)
  let refTag (π : Code) (da : RefPair π) : H π :=
    fun i => (record (refKey π)).graphCopyClearLabelOf (replay (refKey π)).originalRosterTerminalByLeaf
      da.1 da.2 (copies (refKey π) i.val)
  let refRep (π : Code) (z : H π) : RefPair π :=
    if hz : ∃ da : RefPair π, refTag π da = z then hz.choose
    else (word (refKey π) (MBQCOriginalCopyChoices.ofFunction
      (fun j => (fun _ => 0 : NativeMeasuredWord (rawRecord.width j))) 0 rawRecord.count),
      discard (refKey π) (fun _ => false))
  have hRep (h : Hidden) (w : Fine) :
      refTag h.1 (refRep h.1 (tag h w)) = tag h w := by
    have hRef := originalRankedGraphCCZLabel_reference hLayout pubFamily b suffix lam C
      (tapeAt (roster (refKey h.1))) (tapeAt (roster h)) rawRecord (chart (refKey h.1)) (chart h)
      selectedMaster (hSelected (refKey h.1)) (hSelected h) (word h w.1) (discard h w.2)
    have hz : ∃ da : RefPair h.1, refTag h.1 da = tag h w := ⟨(hRef.choose,hRef.choose_spec.choose),hRef.choose_spec.choose_spec⟩
    have he' : refRep h.1 (tag h w) = hz.choose := dif_pos hz
    exact (congrArg (refTag h.1) he').trans hz.choose_spec
  let canonicalColumns (π : Code) (z : H π) :=
    ((replay (refKey π)).originalRosterGraphGatedSliceProduct (record (refKey π)) (copies (refKey π)) (ua (refKey π))
       (refRep π z).1 (refRep π z).2).1
  have hColumnsAt (h : Hidden) (w : Fine) (leaf : PreparationRosterLeaf (TargetOriginalTreeDepth lam C) jobList)
      (hKind : jobList[leaf.1.val]'(leaf.1.isLt) = .ccz) :
      canonicalColumns h.1 (tag h w) leaf.1 leaf.2 = (product h w).1 leaf.1 leaf.2 :=
    originalRankedGraphCCZGatedColumn_onCommonChart hLayout pubFamily b suffix lam C
      (tapeAt (roster (refKey h.1))) (tapeAt (roster h)) rawRecord (chart (refKey h.1)) (chart h)
      selectedMaster (hSelected (refKey h.1)) (hSelected h) (hCodeSame h) (hSelectSame h)
      (fitOn (refKey h.1)) (fitOn h) (leftOn (refKey h.1)) (rightOn (refKey h.1)) (leftOn h) (rightOn h) left right
      (hLeftCharge (roster (refKey h.1))) (hLeftCharge (roster h)) (hRightCharge (roster (refKey h.1))) (hRightCharge (roster h))
      leftFrame rightFrame touched phase (refRep h.1 (tag h w)).1 (word h w.1)
      (refRep h.1 (tag h w)).2 (discard h w.2) (hRep h w) leaf hKind
  have hColumns (h : Hidden) (w : Fine) (i : Fin (cczRootJobIndices jobList).length) (l : Fin (14^TargetOriginalTreeDepth lam C)) :
      canonicalColumns h.1 (tag h w) (originalCCZRosterJobIndex jobList i) (originalCCZRosterLeafIndex (TargetOriginalTreeDepth lam C) i l) =
        (product h w).1 (originalCCZRosterJobIndex jobList i) (originalCCZRosterLeafIndex (TargetOriginalTreeDepth lam C) i l) :=
    hColumnsAt h w ⟨originalCCZRosterJobIndex jobList i,originalCCZRosterLeafIndex (TargetOriginalTreeDepth lam C) i l⟩
      (originalCCZRosterJobIndex_kind i)

  have hSelection (h k : Hidden) (j : Fin (protocolPreparationJobs lam C).length) :
      ((replay h).originalRosterJobLeaves j).selected = ((replay k).originalRosterJobLeaves j).selected :=
    congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C boundary (roster h) (roster k)
      ((hBackground h).trans (hBackground k).symm) j)
  let Gfree := M.submatrix id (mbqcOriginalTerminalMergedWord selectedMaster discardedCipher)
  have hG (h : Hidden) : G h = Gfree.submatrix id (Prod.fst : ((A → Bool) × Unit) → (A → Bool)) :=
    congrArg (fun T : Matrix (Qubits prover.n) (A → Bool) ℂ => T.submatrix id Prod.fst) (hCommonCipher h)
  have hFault (h k : Hidden) : fault h = fault k :=
    originalRosterGraphCCZFault_onCommonChart rawRecord (replay h) (replay k) (cells (roster h)).geometry
      (cells (roster k)).geometry (hSelection h k) square
  have hFourFault (h k : Hidden) : fourFault h = fourFault k :=
    originalRosterGraphFourFault_onCommonChart rawRecord (replay h) (replay k) (cells (roster h)).geometry
      (cells (roster k)).geometry (hSelection h k) square
  have hLeaf (k : Hidden) (i : Fin (cczRootJobIndices (protocolPreparationJobs lam C)).length) :
      (Finset.univ.filter (fun l => fault k i l = true)).card < 2^TargetOriginalTreeDepth lam C :=
    (replay k).originalRosterGraphCCZFault_below_of_low rfl square hMarkBound (record k).pauli i
      (hLowActual k (originalCCZRosterJobIndex (protocolPreparationJobs lam C) i))
  have hActual := originalRankedGraphVisibleRows_centered (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
    (family := pubFamily) spec background H starts tag canonicalColumns envelope mass (Equiv.refl Fine)
    (fun k k' => (hBackground k).trans (hBackground k').symm)
    (protocolNativeCheckedBitCap lam C) (μ^3 : ℕ) Gfree (fun k d a => out k (d,a)) hTargetClock
    (fun k => (cells (roster k)).guardedObserver raw) (fun k q => (product k q).1) fault fourFault
    (fourFault anchor) (fun k q => (product k q).2) G hEnvelope hMass hFineCap hColumns hLeaf hFault
    (fun k => hFourFault k anchor) hG hStarts
    (fun hOut _ _ _ F _ => F.boundary.run.originalCCZForest_checkCap F.boundary.jobs hOut) hSplit
  change acceptedL1 (centerAccepted target ((Fintype.card Hidden : ℂ)⁻¹ • ∑ h : Hidden, ∑ d : D, ∑ a : AM,
    out h (d,a))) ≤ 2*lowError*graphEffectiveCipherMass Gfree
  refine hActual.trans_eq ?_
  exact congrArg (fun g : ℝ => 2*lowError*g)
    (congrArg (fun ft : Fintype (A → Bool) => @graphEffectiveCipherMass (A → Bool) (Qubits prover.n) ft inferInstance Gfree)
      (Subsingleton.elim _ _))
end
