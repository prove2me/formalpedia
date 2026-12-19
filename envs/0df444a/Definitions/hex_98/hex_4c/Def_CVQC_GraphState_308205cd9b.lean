-- Prove2me | Definitions.hex_98.hex_4c.Def_CVQC_GraphState_308205cd9b
-- name    : CVQC_GraphState_308205cd9b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T12:00:42.484682+00:00
-- url     : https://prove2.me/theorems/984c8be1-f789-5c71-99e4-567a9e3470e9
-- title:
--   Graph Four Uniform
-- statement:
--   - **Graph Four Uniform.** The exact positive output and reference budget of the original Four continuation with the unopened CCZ complement retained.
--   - **Graph Four Average Order.** Read the visible disclosure and raw Four reply before averaging the private CCZ and retained Four root pads. The same Four outer operator and nonnegative coefficient can then be used in every pad row of that average.
--   - **Graph Four Weighted Start Sum.** The actual physical start at one visible decoration reply of a passing Four row, with the clear mass removed from the normalized ket.
--   - **Graph Four Low.** Apply the actual original Four pad average to a low graph product. The witnessed exceptional leaves are counted by the same graph Pauli record that appears in the ranked trap estimate.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeGraphFourUniform](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourUniform.lean), [Lem_QSampVerif_ProtocolNativeGraphFourAverageOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourAverageOrder.lean), [Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum.lean), [Lem_QSampVerif_ProtocolNativeGraphFourLow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourLow.lean), [Lem_QSampVerif_ProtocolNativeGraphFourGatedSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourGatedSlice.lean), [Lem_QSampVerif_ProtocolNativeGraphFourGatedStartSum](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourGatedStartSum.lean), [Lem_QSampVerif_ProtocolNativePristineProfileCanonicalReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineProfileCanonicalReference.lean), [Lem_QSampVerif_ProtocolNativePristineRankedFrameMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedFrameMean.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourUniform.lean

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

import Definitions.hex_be.hex_f1.Def_CVQC_OriginalFourDisclosureAndReference


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourUniform


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys
attribute [local irreducible] protocolPreparationJobs protocolPreparationRunTapes protocolPrivatePermutation
  fourTreeNodeOrder originalRosterSelectedGraphPadSplit originalRosterSelectedGraphSplit

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Key (n : ℕ) := cvqcPrivate1_Word n × cvqcPrivate1_Word n
private abbrev cvqcPrivate1_Letter := ZMod 2 × ZMod 2
private abbrev cvqcPrivate1_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate1_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate1_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate1_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : cvqcPrivate1_Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev cvqcPrivate1_Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : cvqcPrivate1_FourJobs jobs, Fin (4^d) → cvqcPrivate1_Key (originalRosterWidth jobs v j)
private abbrev cvqcPrivate1_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

private theorem cvqcPrivate1_originalGraphFour_reindex {A B C Y : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid Y] [Module ℂ Y] (E : A ≃ B × C)
    (hsum : ∀ f : B → C → Y, (Fintype.card A : ℂ)⁻¹ • (∑ a : A, f (E a).1 (E a).2) =
      (Fintype.card C : ℂ)⁻¹ • ∑ c : C, (Fintype.card B : ℂ)⁻¹ • ∑ b : B, f b c)
    (read : A → Y) :
    (Fintype.card A : ℂ)⁻¹ • (∑ a : A, read a) =
      (Fintype.card C : ℂ)⁻¹ • ∑ c : C, (Fintype.card B : ℂ)⁻¹ • ∑ b : B, read (E.symm (b,c)) := by
  simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using hsum (fun b c => read (E.symm (b,c)))

/-- The exact positive output and reference budget of the original
Four continuation with the unopened CCZ complement retained. -/
abbrev OriginalGraphFourUniformResult
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := cvqcPrivate1_Jobs lam C
    let CCZ := cvqcPrivate1_CCZRows v d jobs
    let _Ref' := (CCZ → Bool) × Ref
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate1_Cuts jobs d
    let width := originalRosterWidth jobs v
    let _pattern (j : cvqcPrivate1_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let _Roots := ∀ j, cvqcPrivate1_Key (width j)
    let _D := Path P cut 1
    let _Raw := Path P start N
    let _Q := ∀ i : Fin N, cvqcPrivate1_Key (3*fourOriginalRosterWidth d width i.val)
    let _Leaf := cvqcPrivate1_Leaves jobs v d
    let Table := cvqcPrivate1_Rows v d jobs → cvqcPrivate1_Letter
    let _basis := originalRosterSelectedGraphSplit v d jobs Ref
    ∀ (_observe : Table → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ))
      (_columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate1_Word (jobs[j].resourceRows v) → ℂ)
      (_fault : cvqcPrivate1_FourJobs jobs → Fin (4^d) → Bool)
      (_η : Ref → ℂ) (_aux : Matrix Ref Ref ℂ) (_G : Matrix (Qubits P.n) ((cvqcPrivate1_Rows v d jobs → Bool) × Ref) ℂ), Prop := by
  intro x μ v d jobs CCZ Ref' cut start N width pattern Roots D Raw Q Leaf Table basis observe columns fault η aux G
  exact
      let π := protocolPrivatePermutation lam C (offset x).length reference
      let tapes := protocolPreparationRunTapes lam C (offset x).length reference
      let auxAt (c : CCZ → cvqcPrivate1_Letter) := mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η
      let G' := G.submatrix id basis.symm
      let read (p : Table) :=
        observe p (amplitudeDensity (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η)))
      let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (V.msgBound x)
      let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
      ∃ (css : ∀ i : cvqcPrivate1_FourJobs jobs, AddSubgroup (cvqcPrivate1_Word (width i))) (s : cvqcPrivate1_FourJobs jobs → ℂ)
        (F : FourOriginalRosterClear d width pattern css s 0)
        (outer : (CCZ → cvqcPrivate1_Letter) → D → Raw → Q →
          Matrix (Qubits P.n) (FourOriginalRosterWords d width N × Ref') ℂ)
        (weight : (CCZ → cvqcPrivate1_Letter) → D → Raw → Q → ℝ)
        (w : (CCZ → cvqcPrivate1_Letter) → Leaf → Str × Transcript) (pub : (CCZ → cvqcPrivate1_Letter) → Transcript → Str),
        let kept (c : CCZ → cvqcPrivate1_Letter) := originalGraphFourKeptOutput P front beforeCCZ V lam C
          (fun l => (w c l).1) (fun l => (w c l).2) disclosure decode css (pub c)
        let rootColumn (c : CCZ → cvqcPrivate1_Letter) (root : Roots) :=
          (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j) (auxAt c)
        ProtocolNativeOriginalGraphFourLiteralHistories S b front prior V Pprep suffix offset physicalBase family
          lam C P reference observe w pub ∧
        (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) ∧
        (∀ i, let j := originalRosterJobIndex jobs i
          mixedSingleWalsh (publicFrameSplit (pattern i))
            (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i)) ∧
        (∀ (i : cvqcPrivate1_FourJobs jobs) (y : Fin 3 → cvqcPrivate1_Word (width i)),
          let j := originalRosterJobIndex jobs i
          preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
            (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y) ∧
        (∀ i l, (F i).bad l = fault i l.val) ∧
        (∀ c a r q,
          let past := (w c (fun _ _ => 0)).2
          let disclosed := fun _ : Transcript => disclosure
          let after := adaptiveResourceHistory P disclosed cut 1 a past
          let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) after r css
          let A := adaptivePathKraus P disclosed cut 1 a past
          outer c a r q = (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
            (A*G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1) ∧
        (∀ c c' a r q, outer c a r q = outer c' a r q ∧ weight c a r q = weight c' a r q) ∧
        (∀ c a r q, 0 ≤ weight c a r q ∧ weight c a r q ≤ F.weight) ∧
        (∀ c, (∑ a : D, ∑ r : Raw, ∑ q : Q, weight c a r q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root, bornWeight (outer c a r q *ᵥ rootColumn c root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity (auxAt c))) G') ∧
        (Fintype.card Table : ℂ)⁻¹ • (∑ p, read p) =
          (Fintype.card (CCZ → cvqcPrivate1_Letter) : ℂ)⁻¹ • ∑ c, ∑ a : D, ∑ r : Raw,
            (Fintype.card Roots : ℂ)⁻¹ • ∑ root, ∑ q : Q,
              (weight c a r q : ℂ) • kept c a r root (amplitudeDensity (outer c a r q *ᵥ rootColumn c root))

/-- The output and reference budget of a clean original Four graph
branch, with the same unopened CCZ complement at each Four pad. -/
def ProtocolNativeOriginalGraphFourUniformSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := cvqcPrivate1_Jobs lam C
    let CCZ := cvqcPrivate1_CCZRows v d jobs
    let Ref' := (CCZ → Bool) × Ref
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate1_Cuts jobs d
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate1_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let Roots := ∀ j, cvqcPrivate1_Key (width j)
    let D := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate1_Key (3*fourOriginalRosterWidth d width i.val)
    let Leaf := cvqcPrivate1_Leaves jobs v d
    let Table := cvqcPrivate1_Rows v d jobs → cvqcPrivate1_Letter
    let basis := originalRosterSelectedGraphSplit v d jobs Ref
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (observe : Table → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe →
    ∀ (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate1_Word (jobs[j].resourceRows v) → ℂ)
      (fault : cvqcPrivate1_FourJobs jobs → Fin (4^d) → Bool),
      let π := protocolPrivatePermutation lam C (offset x).length reference
      let tapes := protocolPreparationRunTapes lam C (offset x).length reference
      (∀ i l, fault i l = false →
        let j := originalRosterJobIndex jobs i
        ∃ z : ℂ, columns j (FourRosterReplay.fourLeafIndex d i l) =
          z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) →
      (∀ i, (Finset.univ.filter fun l => fault i l = true).card < 2^d) →
      ∀ (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ) (G : Matrix (Qubits P.n) ((cvqcPrivate1_Rows v d jobs → Bool) × Ref) ℂ),
        OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
          (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
          (family := family) lam C P reference observe columns fault η aux G

/-- The uniform selected graph-pad observer reduces to the actual
accepted Four histories on every fixed unopened CCZ pad table. The
output is a sum over the disclosure reply, original raw Four replies,
retained root key and measured Pauli history, with their exact
original coefficients. -/
theorem protocolNativeOriginalGraph_fourUniform
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    ProtocolNativeOriginalGraphFourUniformSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset)
      (physicalBase := physicalBase) (family := family) (Ref := Ref) lam C P reference := by
  unfold ProtocolNativeOriginalGraphFourUniformSpec
  intro x μ v d jobs CCZ Ref' cut start N width pattern Roots D Raw Q Leaf Table basis
    hFour hPrior hTarget observe hRep columns fault π tapes hClean hLow η aux G
  unfold OriginalGraphFourUniformResult
  intro _π _tapes auxAt G' read disclosure decode
  let E := originalRosterSelectedGraphPadSplit v d jobs
  unfold ProtocolNativeOriginalGraphPadFamily at hRep
  dsimp only at hRep
  choose tape history roster hSuffix hLength hPass hTable hObserve using hRep
  let R := roster (fun _ => 0)
  have hSecret (j : Fin jobs.length) : (secrets tapes).getD j.val false = R.originalJobSecret j := by
    have hPos : j.val < (secrets tapes).length := by
      rw [secrets,List.length_map,← R.rows]
      exact j.isLt
    exact List.getD_eq_getElem _ _ hPos
  have hClear :
      ∀ i l, fault i l = false →
        ∃ z : ℂ, columns (originalRosterJobIndex jobs i) (FourRosterReplay.fourLeafIndex d i l) =
          z • jobs[originalRosterJobIndex jobs i].plainResourceColumn v
            (R.originalJobSecret (originalRosterJobIndex jobs i)) π := by
    intro i l hf
    let j := originalRosterJobIndex jobs i
    have h := hClean i l hf
    change (∃ z : ℂ, columns j (FourRosterReplay.fourLeafIndex d i l) =
      z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) at h
    rw [hSecret j] at h
    exact h
  obtain ⟨css,s,F,hScale,hUnit,hCSS,hSupport,hColumns,hFrame,hBad⟩ :=
    R.originalRosterInitialClear_of_graphColumns columns fault hClear
  have hCommonFrame (i : cvqcPrivate1_FourJobs jobs) :
      let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i) := by
    intro j
    rw [hSecret j]
    exact hFrame i
  have hCommonCSS (i : cvqcPrivate1_FourJobs jobs) (y : Fin 3 → cvqcPrivate1_Word (width i)) :
      let j := originalRosterJobIndex jobs i
      preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y := by
    intro j
    rw [hSecret j]
    exact hCSS i y
  let p (c : CCZ → cvqcPrivate1_Letter) (l : Leaf) := E.symm (l,c)
  have he (c : CCZ → cvqcPrivate1_Letter) (l : Leaf) : E (p c l) = (l,c) := E.apply_symm_apply _
  have hFourPads (c : CCZ → cvqcPrivate1_Letter) (l : Leaf) :
      (roster (p c l)).originalRosterLeafPads = l := by
    rw [← (roster (p c l)).originalRosterSelectedGraphPadSplit_recorded,hTable (p c l)]
    exact congrArg Prod.fst (he c l)
  have hCCZPads (c : CCZ → cvqcPrivate1_Letter) (l m : Leaf) (j : Fin jobs.length) (hCCZ : jobs[j] = .ccz)
      (i : Fin (jobs[j].realCopies d)) :
      (roster (p c l)).originalLeafPads j i.val = (roster (p c m)).originalLeafPads j i.val := by
    apply (roster (p c l)).originalRosterSelectedGraphPadSplit_ccz_eq (roster (p c m)) _ j hCCZ i
    rw [hTable (p c l),hTable (p c m)]
    exact (congrArg Prod.snd (he c l)).trans (congrArg Prod.snd (he c m)).symm
  let w (c : CCZ → cvqcPrivate1_Letter) (l : Leaf) : Str × Transcript := (tape (p c l),history (p c l))
  let pub (c : CCZ → cvqcPrivate1_Letter) := (roster (p c (fun _ _ => 0))).originalRosterPublicNext start
  let kept (c : CCZ → cvqcPrivate1_Letter) := originalGraphFourKeptOutput P front beforeCCZ V lam C
    (fun l => (w c l).1) (fun l => (w c l).2) disclosure decode css (pub c)
  have hLiteral : ProtocolNativeOriginalGraphFourLiteralHistories S b front prior V Pprep suffix offset physicalBase
      family lam C P reference observe w pub := by
    unfold ProtocolNativeOriginalGraphFourLiteralHistories
    intro _x _μ _v _d _bits _jobs _boundary _setup _sourceRounds _π _tapes _cut _E _decode c l
    let t := p c l
    have hPub : (roster t).originalRosterPublicNext start = pub c :=
      (roster t).originalRosterPublicNext_eq_of_recordedKeys (roster (p c (fun _ _ => 0))) start
    exact ⟨hSuffix t,hLength t,hPass t,hObserve t,roster t,hTable t,hPub⟩
  let h₀ := history (fun _ => 0)
  let A₀ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a h₀
  let path₀ (a : D) (r : Raw) := originalRosterReadPath P (R.originalRosterPublicNext start) start
    (beforeCCZ.msgBound x) (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a h₀) r css
  let out₀ (a : D) (r : Raw) (q : Q) :=
    (fourOriginalRosterFramedHistory (path₀ a r).step (path₀ a r).msg (path₀ a r).raw (path₀ a r).select
      (A₀ a * G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
  let wt₀ (a : D) (r : Raw) (q : Q) := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (path₀ a r) F q
  have hLocal (c : CCZ → cvqcPrivate1_Letter) :
      ∃ (out : D → Raw → Q → Matrix (Qubits P.n) (FourOriginalRosterWords d width N × Ref') ℂ)
        (wt : D → Raw → Q → ℝ),
        let rootColumn (root : Roots) :=
          (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j) (auxAt c)
        (∀ a r q,
          let past := (w c (fun _ _ => 0)).2
          let disclosed := fun _ : Transcript => disclosure
          let after := adaptiveResourceHistory P disclosed cut 1 a past
          let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) after r css
          let A := adaptivePathKraus P disclosed cut 1 a past
          out a r q = (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
            (A*G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1) ∧
        (∀ a r q, out a r q = out₀ a r q ∧ wt a r q = wt₀ a r q) ∧
        (∀ a r q, 0 ≤ wt a r q ∧ wt a r q ≤ F.weight) ∧
        (∑ a : D, ∑ r : Raw, ∑ q : Q, wt a r q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root, bornWeight (out a r q *ᵥ rootColumn root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity (auxAt c))) G' ∧
        (Fintype.card Leaf : ℂ)⁻¹ • (∑ l, read (p c l)) =
          ∑ a : D, ∑ r : Raw, (Fintype.card Roots : ℂ)⁻¹ • ∑ root, ∑ q : Q,
            (wt a r q : ℂ) • kept c a r root (amplitudeDensity (out a r q *ᵥ rootColumn root)) := by
    let t := tape ∘ p c
    let h := history ∘ p c
    let R' l := roster (p c l)
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (h (fun _ _ => 0))
    let A (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a (h (fun _ _ => 0))
    let path (a : D) (r : Raw) := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) (past a) r css
    let out (a : D) (r : Raw) (q : Q) :=
      (fourOriginalRosterFramedHistory (path a r).step (path a r).msg (path a r).raw (path a r).select
        (A a * G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    let wt (a : D) (r : Raw) (q : Q) := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (path a r) F q
    unfold ProtocolNativeOriginalFourLeafAverageSpec at hFour
    have hFiber := hFour hPrior hTarget t h R' css s (fun l => hSuffix (p c l)) (fun l => hLength (p c l))
      (fun l => hPass (p c l)) (hFourPads c) (hCCZPads c) hScale
      (fun l => (R' l).originalRosterCSS_of_recordedKeys R css hCSS)
    unfold OriginalRosterTargetLeafAverageResult at hFiber
    dsimp only at hFiber
    obtain ⟨hWeight,hFormula,hMass⟩ := hFiber G' F (auxAt c) fault hSupport hLow hUnit
    have hRows (a : D) (r : Raw) : A a = A₀ a ∧ path a r = path₀ a r :=
      (R' (fun _ _ => 0)).originalGraphFour_publicRows_eq R P cut (beforeCCZ.msgBound x)
        disclosure (h (fun _ _ => 0)) h₀ ((hLength (p c (fun _ _ => 0))).trans (hLength (fun _ => 0)).symm) a r css
    have hCells (a : D) (r : Raw) (q : Q) : out a r q = out₀ a r q ∧ wt a r q = wt₀ a r q := by
      obtain ⟨hA,hP⟩ := hRows a r
      let fold (p : NativePacketReadPath P.n (fun k => 3*fourOriginalRosterWidth d width k))
          (M : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
        (fourOriginalRosterFramedHistory p.step p.msg p.raw p.select
          (M * G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      exact ⟨congrArg₂ fold hP hA,congrArg (fun p => originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) p F q) hP⟩
    refine ⟨out,wt,fun _ _ _ => rfl,hCells,hWeight,hMass,?_⟩
    refine (congrArg ((Fintype.card Leaf : ℂ)⁻¹ • ·) (Finset.sum_congr rfl (fun l _ => ?_))).trans hFormula
    have hPad : (E (p c l)).1 = (R' l).originalRosterLeafPads :=
      (congrArg Prod.fst (he c l)).trans (hFourPads c l).symm
    let load (u : Leaf × (CCZ → cvqcPrivate1_Letter)) := G' *ᵥ F.padded (fun i a => u.1 i a.val) (auxAt u.2)
    have hInput : G *ᵥ (mbqcOriginalTerminalBankPauli (p c l) aux *ᵥ originalRosterGraphColumnVector columns η) =
        load (E (p c l)) :=
      (R' l).originalGraphFour_padFiberInput css s (p c l) columns η aux G F hColumns hPad
    have hColumn := hInput.trans (congrArg load (he c l))
    let observeKet (read : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)) (ψ : QState P.n) := read (amplitudeDensity ψ)
    exact congrArg₂ observeKet (hObserve (p c l)) hColumn
  choose outer weight hOuter hCells hWeight hMass hFormula using hLocal
  have hCommon (c c' : CCZ → cvqcPrivate1_Letter) (a : D) (r : Raw) (q : Q) :
      outer c a r q = outer c' a r q ∧ weight c a r q = weight c' a r q :=
    ⟨(hCells c a r q).1.trans (hCells c' a r q).1.symm,(hCells c a r q).2.trans (hCells c' a r q).2.symm⟩
  refine ⟨css,s,F,outer,weight,w,pub,hLiteral,hColumns,hCommonFrame,hCommonCSS,hBad,hOuter,hCommon,hWeight,hMass,?_⟩
  refine (cvqcPrivate1_originalGraphFour_reindex E (originalRosterSelectedGraphPadSplit_average v d jobs) read).trans ?_
  apply congrArg ((Fintype.card (CCZ → cvqcPrivate1_Letter) : ℂ)⁻¹ • ·)
  exact Finset.sum_congr rfl fun c _ => hFormula c

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourAverageOrder


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- Read the visible disclosure and raw Four reply before averaging
the private CCZ and retained Four root pads. The same Four outer
operator and nonnegative coefficient can then be used in every pad
row of that average. -/
theorem originalGraphFourUniform_averageOrder
    {C D Raw Q Root Op Y : Type*} [Fintype C] [Fintype D] [Fintype Raw] [Fintype Q] [Fintype Root]
    [AddCommMonoid Y] [Module ℂ Y] (anchor : C)
    (outer : C → D → Raw → Q → Op) (weight : C → D → Raw → Q → ℝ)
    (read : C → D → Raw → Root → Op → Y)
    (hCommon : ∀ c k a r q, outer c a r q = outer k a r q ∧ weight c a r q = weight k a r q) :
    (Fintype.card C : ℂ)⁻¹ • ∑ c, ∑ a, ∑ r, (Fintype.card Root : ℂ)⁻¹ •
      ∑ root, ∑ q, (weight c a r q : ℂ) • read c a r root (outer c a r q) =
    ∑ a, ∑ r, ∑ q, (weight anchor a r q : ℂ) • ((Fintype.card C : ℂ)⁻¹ •
      ∑ c, (Fintype.card Root : ℂ)⁻¹ • ∑ root, read c a r root (outer anchor a r q)) := by
  let scalar := (Fintype.card C : ℂ)⁻¹
  let rootScalar := (Fintype.card Root : ℂ)⁻¹
  let term (c : C) (a : D) (r : Raw) (q : Q) (root : Root) :=
    scalar • rootScalar • (weight anchor a r q : ℂ) • read c a r root (outer anchor a r q)
  calc
    _ = ∑ c, ∑ a, ∑ r, ∑ root, ∑ q, term c a r q root := by
      simp only [term,scalar,rootScalar,Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun root _ =>
        Finset.sum_congr rfl fun q _ => ?_
      rw [(hCommon c anchor a r q).1,(hCommon c anchor a r q).2]
    _ = ∑ c, ∑ a, ∑ r, ∑ q, ∑ root, term c a r q root :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ r, ∑ q, ∑ root, term c a r q root := Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ c, ∑ q, ∑ root, term c a r q root :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ q, ∑ c, ∑ root, term c a r q root :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [term,scalar,rootScalar,Finset.smul_sum,smul_comm (weight anchor _ _ _ : ℂ)]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum


set_option autoImplicit false
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

noncomputable section

set_option maxHeartbeats 95000

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes
  protocolPreparationFrontSetup adaptiveResourceHistory adaptivePathKraus originalGraphFourKeptOutput
  protocolNativeRetainedFourOutput

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate3_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate3_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Key (n : ℕ) := cvqcPrivate3_Word n × cvqcPrivate3_Word n
private abbrev cvqcPrivate3_Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : cvqcPrivate3_FourJobs (cvqcPrivate3_Jobs lam C), Fin (4^cvqcPrivate3_D lam C) → cvqcPrivate3_Key (originalRosterWidth (cvqcPrivate3_Jobs lam C) (cvqcPrivate3_V lam C) j)
private abbrev cvqcPrivate3_Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C), Fin ((cvqcPrivate3_Jobs lam C)[a.1].resourceRows (cvqcPrivate3_V lam C))
private abbrev cvqcPrivate3_CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) → ZMod 2 × ZMod 2
private abbrev cvqcPrivate3_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate3_Jobs lam C).length, Fin ((cvqcPrivate3_Jobs lam C)[j].realCopies (cvqcPrivate3_D lam C)) →
    cvqcPrivate3_Word ((cvqcPrivate3_Jobs lam C)[j].resourceRows (cvqcPrivate3_V lam C)) → ℂ
private abbrev cvqcPrivate3_Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (cvqcPrivate3_Jobs lam C)).length → Fin (14^cvqcPrivate3_D lam C) → Bool
private abbrev cvqcPrivate3_Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourReportSlots lam C

private abbrev cvqcPrivate3_StartBoundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks
private abbrev cvqcPrivate3_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

set_option genSizeOf false in
set_option maxHeartbeats 250000 in
/-- The actual physical start at one visible decoration reply of a
passing Four row, with the clear mass removed from the normalized ket. -/
structure OriginalGraphFourStartFactor
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate3_Slots lam C) where
  boundary : cvqcPrivate3_StartBoundary Vfy beforeCCZ Pprep split tracks lam C
  pads : OriginalCCZPhysicalBoundaryFamily boundary.run boundary.member 0 Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
  outer : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ
  marked : Fin (cczRootJobIndices boundary.run.jobs).length → Fin (14^cvqcPrivate3_D lam C) → Bool
  clear : Fin (cczRootJobIndices boundary.run.jobs).length → MagicSource (cvqcPrivate3_D lam C) → RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ
  invariant : boundary.run.OriginalCCZForestClearInvariant marked 0 clear
  geometry : ∀ (p : boundary.run.originalCCZForestSlots lam C 0 boundary.member → Pad (Positions (cvqcPrivate3_V lam C))),
    boundary.run.SuffixGeometryEq (pads.witness p).run
  histories : ∀ (p : boundary.run.originalCCZForestSlots lam C 0 boundary.member → Pad (Positions (cvqcPrivate3_V lam C))),
    ProtocolOriginalForestTargetData prior bank retained offset boundary.layout.place order slots
    (pads.witness p) (pads.fresh p)
  weight : ℝ

def OriginalGraphFourStartFactor.read
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
    {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate3_Slots lam C}
    (F : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
    (hDepth : 0 < cvqcPrivate3_D lam C) : cvqcPrivate3_Output lam C :=
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := R.originalCCZForestPlaceOn placed (R.originalCCZForestSlots lam C 0 A.member)
  let blank (x : Qubits (Pprep lam C).n) : ℂ := if (ambientPacketBasis chart x).2 = (fun _ => false) then 1 else 0
  let fresh := targetOriginalFreshPacketPlacement A.layout R A.jobs A.roster hDepth A.seed
  let K := R.originalCCZForestSlots lam C 0 A.member → Pad (Positions (cvqcPrivate3_V lam C))
  (Fintype.card K : ℂ)⁻¹ • ∑ p : K,
    let W := F.pads.witness p
    let ψ := R.originalCCZForestPureKet W.layout A.jobs 0 A.member
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots F.clear
      (occupiedPadValue p) order fresh (fun _ _ => 1) blank
    protocolNativeRetainedFourOutput Vfy lam C P (beforeCCZ.rounds (commonInput lam C)) W.tape W.prior
      (amplitudeDensity (F.outer *ᵥ ψ))

private theorem cvqcPrivate3_amplitudeDensity_smul_unit {A : Type*} (c : ℂ) (u : A → ℂ) :
    amplitudeDensity (c • u) = ((‖c‖ ^ 2 : ℝ) : ℂ) • amplitudeDensity u := by
  ext x y
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,star_mul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

private theorem cvqcPrivate3_originalGraphFourNormalized_spectator
    {v d : ℕ} {jobs : List PreparationTreeKind} (P : Prover)
    (css : ∀ i : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (originalRosterWidth jobs v i))) (s : cvqcPrivate3_FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate3_Word (jobs[j].resourceRows v) → ℂ)
    (η : Unit → ℂ) (c : OriginalRosterCCZRows v d jobs → ZMod 2 × ZMod 2) :
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate3_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let Q := FourOriginalRosterWords d width (cvqcPrivate3_Cuts jobs d)
    ∀ (root : ∀ i : cvqcPrivate3_FourJobs jobs, cvqcPrivate3_Key (width i))
      (G : Matrix (Qubits P.n) (Q × ((OriginalRosterCCZRows v d jobs → Bool) × Unit)) ℂ),
    let column (ζ : Unit → ℂ) := (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterCCZGraphComplement columns ζ)
    amplitudeDensity (G *ᵥ column η) = ((‖η ()‖ ^ 2 : ℝ) : ℂ) • amplitudeDensity (G *ᵥ column (fun _ => 1)) := by
  intro width pattern Q root G column
  have hComplement : originalRosterCCZGraphComplement columns η =
      η () • originalRosterCCZGraphComplement columns (fun _ : Unit => 1) := by
    funext ⟨z,⟨⟩⟩
    simp only [originalRosterCCZGraphComplement,Pi.smul_apply,smul_eq_mul,mul_one]
    exact mul_comm _ _
  have hColumn : column η = η () • column (fun _ => 1) := by
    change (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c 1 *ᵥ originalRosterCCZGraphComplement columns η) = _
    rw [hComplement,Matrix.mulVec_smul]
    funext z
    simp only [column,FourOriginalRosterClear.padded,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hColumn,Matrix.mulVec_smul,cvqcPrivate3_amplitudeDensity_smul_unit]

private abbrev cvqcPrivate3_DisclosurePath (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  Path P (front.rounds (commonInput lam C)) 1
private abbrev cvqcPrivate3_FourRawPath (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  Path P (front.rounds (commonInput lam C)+1) (cvqcPrivate3_Cuts (cvqcPrivate3_Jobs lam C) (cvqcPrivate3_D lam C))
private abbrev cvqcPrivate3_FourPauli (lam : ℕ) (C : TargetCircuit) :=
  ∀ i : Fin (cvqcPrivate3_Cuts (cvqcPrivate3_Jobs lam C) (cvqcPrivate3_D lam C)), cvqcPrivate3_Key (3*fourOriginalRosterWidth (cvqcPrivate3_D lam C)
    (originalRosterWidth (cvqcPrivate3_Jobs lam C) (cvqcPrivate3_V lam C)) i.val)
private abbrev cvqcPrivate3_DecorationPath (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  Path P (front.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)
private abbrev cvqcPrivate3_AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (cvqcPrivate3_D lam C) (originalRosterWidth (cvqcPrivate3_Jobs lam C) (cvqcPrivate3_V lam C)) (cvqcPrivate3_Cuts (cvqcPrivate3_Jobs lam C) (cvqcPrivate3_D lam C)) ×
    ((OriginalRosterCCZRows (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) → Bool) × Unit)

def OriginalGraphFourStartFactor.matches
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
    {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate3_Slots lam C}
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
    (reference : Str) (bits base sourceRounds : ℕ)
    (columns : cvqcPrivate3_Cols lam C) (fault : cvqcPrivate3_Fault lam C) (weight : ℝ)
    (G : Matrix (Qubits P.n) (cvqcPrivate3_AfterFour lam C) ℂ) (q : cvqcPrivate3_DecorationPath front lam C P) : Prop :=
    let x := commonInput lam C
    let v := cvqcPrivate3_V lam C
    let d := cvqcPrivate3_D lam C
    let jobs := cvqcPrivate3_Jobs lam C
    let deco := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let first := (offset x).length
    let π := protocolPrivatePermutation lam C first reference
    let tapes := protocolPreparationRunTapes lam C first reference
    let A := cell.boundary
    let R := A.run
    ∃ (keys : List Str) (H : FourRosterReplay v d bits base (Pprep lam C).n sourceRounds
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys),
      A.layout.place = H.originalWirePlacement ∧
      A.seed = NativeCCZKeyState.initial (Pprep lam C).n R.nodes ∧
      A.layout.perm = flatTrapPermutation R.π ∧ flatTrapPermutation R.π = π ∧
      R.orders = FourRosterReplay.secrets tapes ∧ A.tape.drop first = reference.drop first ∧
      (∀ p,
        let W := cell.pads.witness p
        W.tape.drop first = reference.drop first ∧ W.run.orders = FourRosterReplay.secrets tapes ∧
        ∃ keys : List Str, W.layout.MatchesFourData bits base sourceRounds π tapes keys) ∧
      cell.marked = (fun j => fault (R.originalCCZForestStartJobIndex A.jobs j)) ∧
      cell.clear = (fun j => Sum.elim (R.originalCCZForestStartGraphLeaf A.jobs columns cell.marked j)
        (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      cell.weight = weight * R.originalCCZForestStartGraphWeight A.jobs columns ∧
      cell.outer = (adaptivePathKraus P (H.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q [] *
        H.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) G).submatrix id H.originalRosterAfterFourCCZDecoration

/-- An exact sum of the normalized physical starts of the admitted
visible Four rows, with a uniform clear mass bound. -/
def OriginalGraphFourStartSum
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate3_Slots lam C)
    (hDepth : 0 < cvqcPrivate3_D lam C) (mass : ℝ) (output : cvqcPrivate3_Output lam C)
    (certify : cvqcPrivate3_DisclosurePath front lam C P → cvqcPrivate3_FourRawPath front lam C P → cvqcPrivate3_FourPauli lam C → cvqcPrivate3_DecorationPath front lam C P →
      OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
        (split := split) (tracks := tracks) lam C P bank retained offset order slots → Prop) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let d := cvqcPrivate3_D lam C
    let jobs := cvqcPrivate3_Jobs lam C
    let v := cvqcPrivate3_V lam C
    let N := cvqcPrivate3_Cuts jobs d
    let Dsc := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate3_Key (3*fourOriginalRosterWidth d (originalRosterWidth jobs v) i.val)
    let Deco := Path P (start+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)
    ∃ (live : Dsc → Raw → Prop)
      (cell : ∀ a r, Q → live a r → Deco → OriginalGraphFourStartFactor
        (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
        lam C P bank retained offset order slots),
      (∀ a r q h t, 0 ≤ (cell a r q h t).weight ∧ (cell a r q h t).weight ≤ mass ∧ certify a r q t (cell a r q h t)) ∧
      output =
        ∑ a : Dsc, ∑ r : Raw, ∑ q : Q, if h : live a r then
          ∑ t : Deco, ((cell a r q h t).weight : ℂ) • (cell a r q h t).read hDepth
        else 0

theorem OriginalGraphFourStartSum.zero
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate3_Slots lam C) (hDepth : 0 < cvqcPrivate3_D lam C) (mass : ℝ)
    (certify : cvqcPrivate3_DisclosurePath front lam C P → cvqcPrivate3_FourRawPath front lam C P → cvqcPrivate3_FourPauli lam C → cvqcPrivate3_DecorationPath front lam C P →
      OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
        (split := split) (tracks := tracks) lam C P bank retained offset order slots → Prop) :
    OriginalGraphFourStartSum (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass 0 certify := by
  unfold OriginalGraphFourStartSum
  dsimp only
  exact ⟨fun _ _ => False,fun _ _ _ h => h.elim,fun _ _ _ h => h.elim,by simp⟩

/-- The live original physical factors use the actual code and order
tape and the same public Four history on the incoming graph ciphertext. -/
def OriginalGraphActualFourStartSum
    {S : QFHEScheme} {b : ℕ} {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : cvqcPrivate3_Slots lam C) (hDepth : 0 < cvqcPrivate3_D lam C) (bits base sourceRounds : ℕ)
    (observe : (cvqcPrivate3_Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] cvqcPrivate3_Output lam C)
    (columns : cvqcPrivate3_Cols lam C) (fault : cvqcPrivate3_Fault lam C) (fourFault : cvqcPrivate3_FourJobs (cvqcPrivate3_Jobs lam C) → Fin (4^cvqcPrivate3_D lam C) → Bool) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((cvqcPrivate3_Rows lam C → Bool) × Unit) ℂ) (mass : ℝ) (output : cvqcPrivate3_Output lam C) : Prop :=
    let x := commonInput lam C
    let v := cvqcPrivate3_V lam C
    let d := cvqcPrivate3_D lam C
    let jobs := cvqcPrivate3_Jobs lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate3_Cuts jobs d
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate3_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let order (i : TargetCCZIndex lam C) := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C (offset x).length reference)
    let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
    output = 0 ∨
    ∃ (css : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (cvqcPrivate3_Word (width j))) (s : cvqcPrivate3_FourJobs jobs → ℂ)
      (F : FourOriginalRosterClear d width pattern css s 0)
      (w : cvqcPrivate3_CCZ lam C → cvqcPrivate3_Leaves lam C → Str × Transcript) (pub : cvqcPrivate3_CCZ lam C → Transcript → Str)
      (weight : cvqcPrivate3_DisclosurePath front lam C P → cvqcPrivate3_FourRawPath front lam C P → cvqcPrivate3_FourPauli lam C → ℝ),
      ProtocolNativeOriginalGraphFourLiteralHistories S b front prior Vfy Pprep suffix offset physicalBase family
        lam C P reference observe w pub ∧
      (∀ i l, (F i).bad l = fourFault i l.val) ∧
      let zero : cvqcPrivate3_CCZ lam C := fun _ => 0
      let next := pub zero
      let initial := (w zero (fun _ _ => 0)).2
      let E := originalRosterSelectedGraphSplit v d jobs Unit
      let path (a : cvqcPrivate3_DisclosurePath front lam C P) (r : cvqcPrivate3_FourRawPath front lam C P) :=
        originalRosterReadPath P next start (beforeCCZ.msgBound x)
          (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial) r css
      let outer (a : cvqcPrivate3_DisclosurePath front lam C P) (r : cvqcPrivate3_FourRawPath front lam C P) (q : cvqcPrivate3_FourPauli lam C) :=
        (fourOriginalRosterFramedHistory (path a r).step (path a r).msg (path a r).raw (path a r).select
          (adaptivePathKraus P (fun _ => disclosure) cut 1 a initial * G.submatrix id E.symm)
          F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      OriginalGraphFourStartSum (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
        (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass output
        (fun a r q t cell => cell.matches (front := front) reference bits base sourceRounds columns fault
          (‖η ()‖ ^ 2 * weight a r q) (outer a r q) t)

def ProtocolNativeOriginalGraphFourWeightedStartSumSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (slots : cvqcPrivate3_Slots lam C) (hDepth : 0 < cvqcPrivate3_D lam C) : Prop :=
    let x := commonInput lam C
    let v := cvqcPrivate3_V lam C
    let d := cvqcPrivate3_D lam C
    let jobs := cvqcPrivate3_Jobs lam C
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate3_Cuts jobs d
    let deco := start+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let last := beforeCCZ.rounds x
    let Dsc := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate3_Key (3*fourOriginalRosterWidth d (originalRosterWidth jobs v) i.val)
    let Deco := Path P deco count
    let _width := originalRosterWidth jobs v
    let _pattern (j : cvqcPrivate3_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let order (i : TargetCCZIndex lam C) := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C (offset x).length reference)
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    prior.rounds x = last+protocolCCZDistillationRounds lam C →
    (∀ tape (tr : Transcript), tr.length < prior.rounds x →
      Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr)) →
    ∀ (observe : (cvqcPrivate3_Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] cvqcPrivate3_Output lam C)
      (columns : cvqcPrivate3_Cols lam C) (fault : cvqcPrivate3_Fault lam C)
      (η : Unit → ℂ) (G : Matrix (Qubits P.n) ((cvqcPrivate3_Rows lam C → Bool) × Unit) ℂ),
    (∀ i l, fault i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ z : ℂ, columns j (originalCCZRosterLeafIndex d i l) =
        z • (jobs[j.val]'j.isLt).plainResourceColumn v ((secrets tapes).getD j.val false) π) →
    ∀ (fourFault : cvqcPrivate3_FourJobs jobs → Fin (4^d) → Bool),
    OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior)
      (V := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) lam C P reference observe columns fourFault η 1 G →
    let mass := bornWeight (fun y : cvqcPrivate3_Rows lam C → Bool => originalRosterGraphColumnVector columns η (y,()))
    let read (p : cvqcPrivate3_Rows lam C → ZMod 2 × ZMod 2) :=
      observe p (amplitudeDensity (G *ᵥ (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ
        originalRosterGraphColumnVector columns η)))
    OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      bits (physicalBase x).length sourceRounds observe columns fault fourFault η G mass ((Fintype.card (cvqcPrivate3_Rows lam C → ZMod 2 × ZMod 2) : ℂ)⁻¹ • (∑ p, read p))

set_option maxHeartbeats 250000 in
/-- Regroup the genuine graph pad average into uniformly padded
physical CCZ starts. The actual Four guard determines admission and
the graph clear mass bounds every inherited decoration coefficient. -/
theorem protocolNativeOriginalGraphFour_weightedStartSum
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained context targetSeed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (hPassing : ProtocolNativeGraphFourPassingCCZSpec (S := S) (b := b) (front := front)
      (beforeCCZ := beforeCCZ) (prior := prior) (V := Vfy) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (family := family)
      (Ref := Unit) lam C P reference)
    (hStarts : ProtocolNativeGraphFourAdmittedPadStarts (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) bank retained split tracks lam C P reference)
    (slots : cvqcPrivate3_Slots lam C) (hDepth : 0 < cvqcPrivate3_D lam C) (hSeed : TargetInitialFromViewSpec context targetSeed) :
    ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior)
      (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (bank := bank) (retained := retained) (family := family) (split := split) (tracks := tracks)
      lam C P reference slots hDepth := by
  unfold ProtocolNativeOriginalGraphFourWeightedStartSumSpec
  intro x v d jobs cut start N deco count last Dsc Raw Q Deco width pattern π tapes order setup sourceRounds bits
    hPrior hTarget hFrontPass hPriorPass hClock hNext observe columns fault η G hClean fourFault hFour mass read
  obtain ⟨css,s,F,outer,weight,w,pub,hLiteral,hColumns,hFrame,hCSS,hBad,hOuter,hCommon,hWeight,hRef,hResult⟩ := hFour
  let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
  let decode o := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some o)
  let zero : cvqcPrivate3_CCZ lam C := fun _ => 0
  let path (a : Dsc) (r : Raw) (c : cvqcPrivate3_CCZ lam C) :=
    originalRosterReadPath (v := v) (d := d) (jobs := jobs) P (pub c) start (beforeCCZ.msgBound x)
      (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2) r css
  let pass (a : Dsc) (r : Raw) (c : cvqcPrivate3_CCZ lam C) :=
    ∃ measured, (path a r c).passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
  let live (a : Dsc) (r : Raw) := ∀ c, pass a r c
  let kept (c : cvqcPrivate3_CCZ lam C) (a : Dsc) (r : Raw) (root : TargetOriginalFourRootPads v lam C) :=
    originalGraphFourKeptOutput P front beforeCCZ Vfy lam C (fun l => (w c l).1) (fun l => (w c l).2)
      disclosure decode css (pub c) a r root
  let ket (ζ : Unit → ℂ) (c : cvqcPrivate3_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterCCZGraphComplement columns ζ)
  let readFour (ζ : Unit → ℂ) (c : cvqcPrivate3_CCZ lam C) (a : Dsc) (r : Raw) (root : TargetOriginalFourRootPads v lam C)
      (M : Matrix (Qubits P.n) (FourOriginalRosterWords d width N ×
        ((OriginalRosterCCZRows v d jobs → Bool) × Unit)) ℂ) :=
    kept c a r root (amplitudeDensity (M *ᵥ ket ζ c root))
  let atVisible (ζ : Unit → ℂ) (a : Dsc) (r : Raw) (q : Q) :=
    (Fintype.card (cvqcPrivate3_CCZ lam C) : ℂ)⁻¹ • ∑ c,
      (Fintype.card (TargetOriginalFourRootPads v lam C) : ℂ)⁻¹ • ∑ root, readFour ζ c a r root (outer zero a r q)
  have hRegroup := originalGraphFourUniform_averageOrder zero outer weight (readFour η) hCommon
  have hSelected := protocolNativeGraphFourSelectedPrefixes S b front prior Vfy Pprep suffix offset physicalBase family
    lam C P reference observe w pub hLiteral
  have hGuard := (ProtocolNativeGraphFourSelectedPrefixes.readPath_eq (beforeCCZ := beforeCCZ)
    lam C P reference w pub hSelected).sharedAcceptance
  have hStart := protocolNativeGraphFour_physicalStart lam C P reference hStarts w pub hSelected slots
  let exactOuter (a : Dsc) (r : Raw) (q : Q) :=
    (fourOriginalRosterFramedHistory (path a r zero).step (path a r zero).msg (path a r zero).raw
      (path a r zero).select (adaptivePathKraus P (fun _ => disclosure) cut 1 a (w zero (fun _ _ => 0)).2 *
        G.submatrix id (originalRosterSelectedGraphSplit v d jobs Unit).symm) F
      (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
  have hExactOuter (a : Dsc) (r : Raw) (q : Q) : outer zero a r q = exactOuter a r q := hOuter zero a r q
  let scaled (a : Dsc) (r : Raw) (q : Q) := ‖η ()‖ ^ 2 * weight zero a r q
  have hRow (a : Dsc) (r : Raw) (q : Q) (hp : live a r) :
      ∃ cell : Deco → OriginalGraphFourStartFactor
          (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
          lam C P bank retained offset order slots,
        (∀ t, 0 ≤ (cell t).weight ∧ (cell t).weight ≤ mass ∧
          (cell t).matches (front := front) reference bits (physicalBase x).length sourceRounds columns fault
            (scaled a r q) (exactOuter a r q) t) ∧
        (weight zero a r q : ℂ) • atVisible η a r q =
          ∑ t : Deco, ((cell t).weight : ℂ) • (cell t).read hDepth := by
    have hScale : 0 ≤ scaled a r q := mul_nonneg (sq_nonneg _) (hWeight zero a r q).1
    have hAvg := protocolNativeGraphFour_commonDecorationAverage lam C P reference hPassing w pub slots hDepth hSeed
      (scaled a r q) hScale hStart hPrior hTarget hFrontPass hPriorPass hClock hNext observe hLiteral css s hFrame hCSS
      columns fault hClean (fun _ => 1) 1 disclosure a r (outer zero a r q) hp
    obtain ⟨A,L,operators,keys,H,hOperators,hAnchor,hData,hInv,hEq⟩ := hAvg
    simp only [Matrix.one_mulVec] at hOperators
    let cell (t : Deco) : OriginalGraphFourStartFactor
        (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
        lam C P bank retained offset order slots :=
      { boundary := A t
        pads := L t
        outer := operators t
        marked := fun j => fault ((A t).run.originalCCZForestStartJobIndex (A t).jobs j)
        clear := fun j => Sum.elim
          ((A t).run.originalCCZForestStartGraphLeaf (A t).jobs columns
            (fun j => fault ((A t).run.originalCCZForestStartJobIndex (A t).jobs j)) j)
          (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
        invariant := (hInv t).1
        geometry := fun p => (hData t p).1
        histories := fun p => (hData t p).2.1
        weight := scaled a r q * (A t).run.originalCCZForestStartGraphWeight (A t).jobs columns }
    refine ⟨cell,fun t => ⟨(hInv t).2,?_,?_⟩,?_⟩
    · exact originalRosterGraphFour_startWeight_le (A t).run (A t).jobs columns η
        (weight zero a r q) css s F hColumns (hWeight zero a r q).2
    · obtain ⟨hPlace,hInitial,hPerm,hCode,hOrders,hSuffix⟩ := hAnchor t
      refine ⟨keys,H,hPlace,hInitial,hPerm,hCode,hOrders,hSuffix,?_,rfl,rfl,rfl,?_⟩
      · exact fun p => (hData t p).2.2
      · exact (hOperators t).trans (congrArg (fun M =>
          (adaptivePathKraus P (H.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count t [] *
            H.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id H.originalRosterAfterFourCCZDecoration)
          (hExactOuter a r q))
    · have hSpectator (c : cvqcPrivate3_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :
          readFour η c a r root (outer zero a r q) = ((‖η ()‖ ^ 2 : ℝ) : ℂ) •
            readFour (fun _ => 1) c a r root (outer zero a r q) := by
        change kept c a r root (amplitudeDensity (outer zero a r q *ᵥ ket η c root)) = _
        rw [cvqcPrivate3_originalGraphFourNormalized_spectator P css s columns η c root (outer zero a r q),map_smul]
      have hVisible : atVisible η a r q = ((‖η ()‖ ^ 2 : ℝ) : ℂ) • atVisible (fun _ => 1) a r q := by
        simp only [atVisible,hSpectator,Finset.smul_sum,smul_comm (((‖η ()‖ ^ 2 : ℝ) : ℂ))]
      rw [hVisible,smul_smul,mul_comm (weight zero a r q : ℂ),← Complex.ofReal_mul]
      exact hEq
  let cell (a : Dsc) (r : Raw) (q : Q) (hp : live a r) := (hRow a r q hp).choose
  unfold OriginalGraphActualFourStartSum
  refine Or.inr ⟨css,s,F,w,pub,weight zero,hLiteral,hBad,?_⟩
  unfold OriginalGraphFourStartSum
  refine ⟨live,cell,fun a r q h t => (hRow a r q h).choose_spec.1 t,?_⟩
  refine hResult.trans (hRegroup.trans ?_)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hp : live a r
  · rw [dif_pos hp]
    exact (hRow a r q hp).choose_spec.2
  · rw [dif_neg hp]
    have hFailed : ∀ c, ¬ pass a r c := (hGuard css disclosure a r).resolve_left hp
    have hZero (c : cvqcPrivate3_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :
        readFour η c a r root (outer zero a r q) = 0 := by
      have h := (hPassing hPrior hTarget hFrontPass hPriorPass observe w pub disclosure hLiteral css s hFrame
        columns η 1 c a r root (outer zero a r q)).1 (hFailed c)
      change kept c a r root = 0 at h
      simp only [h,LinearMap.zero_apply,readFour]
    simp only [hZero,Finset.sum_const_zero,smul_zero]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourLow


set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation
open TrapCode TriorthogonalCCZ FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate4_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_Letter := ZMod 2 × ZMod 2
private abbrev cvqcPrivate4_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate4_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : cvqcPrivate4_Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev cvqcPrivate4_Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate4_Word (jobs[j].resourceRows v) → ℂ
private abbrev cvqcPrivate4_Pauli (plans : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j)

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes

/-- Apply the actual original Four pad average to a low graph product.
The witnessed exceptional leaves are counted by the same graph Pauli
record that appears in the ranked trap estimate. -/
theorem protocolNativeOriginalGraph_fourUniform_onLow
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {base ambient sourceRounds gates reports bits K : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := cvqcPrivate4_Jobs lam C
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let Ref' := (cvqcPrivate4_CCZRows v d jobs → Bool) × Ref
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (observe : (cvqcPrivate4_Rows v d jobs → cvqcPrivate4_Letter) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe →
    ∀ (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
      (marks : Finset (Fin K)) (pauli : cvqcPrivate4_Pauli plans) (hMarks : marks.card ≤ 2*(8*μ)),
    (∀ j, R.originalRosterGraphHighEvent j marks pauli (μ^3) = false) →
    ∀ (columns : cvqcPrivate4_Columns v d jobs) (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ)
      (G : Matrix (Qubits P.n) ((cvqcPrivate4_Rows v d jobs → Bool) × Ref) ℂ),
    (∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks pauli →
      ∃ c : ℂ, columns a.1 a.2 = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) →
    OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) lam C P reference observe columns (R.originalRosterGraphFourFault marks pauli) η aux G := by
  intro x μ v d jobs π tapes plans Ref' hFour hPrior hTarget observe hRep R marks pauli hMarks hLow columns η aux G hClean
  let fault := R.originalRosterGraphFourFault marks pauli
  have hPlain := R.originalRosterGraphFourFault_clean marks pauli columns hClean
  have hCount (i : Fin (fourPreparationJobIndices jobs).length) :
      ((Finset.univ : Finset (Fin (4^d))).filter (fun l => fault i l = true)).card < 2^d :=
    R.originalRosterGraphFourFault_below_of_low (rfl : d = Nat.clog 2 (μ^3+2*(8*μ)+1)) marks hMarks pauli i
      (hLow (originalRosterJobIndex jobs i))
  have hUniform := protocolNativeOriginalGraph_fourUniform (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
    (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
    (family := family) (Ref := Ref) lam C P reference
  exact hUniform hFour hPrior hTarget observe hRep columns fault hPlain hCount η aux G

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourGatedSlice


set_option autoImplicit false
set_option maxHeartbeats 30000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection
open TrapCode TriorthogonalCCZ FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes

private abbrev cvqcPrivate5_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate5_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate5_Selected (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate5_Pad (v d : ℕ) (jobs : List PreparationTreeKind) := cvqcPrivate5_Selected v d jobs → ZMod 2 × ZMod 2
private abbrev cvqcPrivate5_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : cvqcPrivate5_Selected v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev cvqcPrivate5_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private abbrev cvqcPrivate5_GatedFourUniformStatement
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := cvqcPrivate5_Jobs lam C
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let Ref' := (cvqcPrivate5_CCZRows v d jobs → Bool) × Unit
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (observe : cvqcPrivate5_Pad v d jobs → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe →
    ∀ (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
      (r : MBQCOriginalRankedGraphRecord P plans Ref cap start) (copies : J ≃ Fin plans.length)
      (cipher : (cvqcPrivate5_Rows plans → Bool) → Q) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : MBQCOriginalDecodedWords r.width 0 r.count) (a z : cvqcPrivate5_Drop R.originalRosterTerminalByLeaf → Bool)
      (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ)),
    (∀ j, R.originalRosterGraphHighEvent j marks r.pauli (μ^3) = false) →
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    ∀ (hd : pass dec), keep (strict.symm ⟨dec,hd⟩) →
    let product := R.originalRosterGraphGatedSliceProduct r copies u dec a
    let selected := R.originalRosterTerminalByLeaf
    let G := (N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)).submatrix id
      (Prod.fst : ((cvqcPrivate5_Selected v d jobs → Bool) × Unit) → (cvqcPrivate5_Selected v d jobs → Bool))
    (∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks r.pauli →
      ∃ c : ℂ, product.1 a.1 a.2 = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) →
    ((r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1 =
      (Fintype.card (cvqcPrivate5_Pad v d jobs) : ℂ)⁻¹ • ∑ p : cvqcPrivate5_Pad v d jobs, observe p (amplitudeDensity (G *ᵥ
        (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterGraphColumnVector product.1 product.2)))) ∧
    OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) lam C P reference observe product.1 (R.originalRosterGraphFourFault marks r.pauli) product.2
        (1 : Matrix Unit Unit ℂ) G

/-- A kept low graph slice enters the native Four average with the
same ciphertext, selected leaf columns and discarded spectator.
The selected-pad identity is pointwise in the original decoded and
discarded records. -/
theorem protocolNativeOriginalGraph_gatedSlice_fourUniform_onLow
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    cvqcPrivate5_GatedFourUniformStatement (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) (Ref := Ref) (J := J) (Q := Q) (base := base) (ambient := ambient)
      (sourceRounds := sourceRounds) (gates := gates) (reports := reports) (bits := bits) (K := K) (cap := cap)
      (start := start) (keys := keys) lam C P reference := by
  unfold cvqcPrivate5_GatedFourUniformStatement
  intro x μ v d jobs π tapes plans Ref' hFour hPrior hTarget observe hRep R r copies cipher keep u N dec a z
    marks hMarks hLow pass strict hd hk product selected G hClean
  refine ⟨?_,?_⟩
  · have hRead := R.originalRosterGraphRecordedGatedSlice_product r copies cipher keep observe u N dec a z
    change (r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1 =
      if hd : pass dec then
        if keep (strict.symm ⟨dec,hd⟩) then (Fintype.card (cvqcPrivate5_Pad v d jobs) : ℂ)⁻¹ •
          ∑ p : cvqcPrivate5_Pad v d jobs, observe p (amplitudeDensity (G *ᵥ
            (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterGraphColumnVector product.1 product.2)))
        else 0
      else 0 at hRead
    simpa only [dif_pos hd,if_pos hk] using hRead
  · exact protocolNativeOriginalGraph_fourUniform_onLow (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) (Ref := Unit) lam C P reference hFour hPrior hTarget observe hRep R marks r.pauli hMarks hLow
      product.1 product.2 1 G hClean

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourGatedStartSum


set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection
open TrapCode TriorthogonalCCZ FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes
  protocolPreparationFrontSetup ProtocolNativeOriginalGraphPadFamily OriginalGraphActualFourStartSum

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate6_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate6_Selected (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate6_CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : cvqcPrivate6_Selected v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev cvqcPrivate6_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate6_Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourReportSlots lam C

def ProtocolNativeOriginalGraphGatedStartSumSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (slots : cvqcPrivate6_Slots lam C) (hDepth : 0 < cvqcPrivate6_D lam C) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := cvqcPrivate6_V lam C
    let d := cvqcPrivate6_D lam C
    let jobs := cvqcPrivate6_Jobs lam C
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let Ref' := (cvqcPrivate6_CCZRows v d jobs → Bool) × Unit
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length reference)
    let actualRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior Vfy Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    prior.rounds x = beforeCCZ.rounds x+protocolCCZDistillationRounds lam C →
    (∀ tape (tr : Transcript), tr.length < prior.rounds x →
      Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr)) →
    ∀ (observe : (cvqcPrivate6_Selected v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ((∀ p, observe p = 0) ∨
      ProtocolNativeOriginalGraphPadFamily S b front prior Vfy Pprep suffix offset physicalBase family lam C P reference observe) →
    ∀ (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
      (r : MBQCOriginalRankedGraphRecord P plans Ref cap start) (copies : J ≃ Fin plans.length)
      (cipher : (cvqcPrivate6_Rows plans → Bool) → Q) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : MBQCOriginalDecodedWords r.width 0 r.count) (a z : cvqcPrivate6_Drop R.originalRosterTerminalByLeaf → Bool)
      (marks : Finset (Fin K)),
    marks.card ≤ 2*(8*μ) →
    (∀ j, R.originalRosterGraphHighEvent j marks r.pauli (μ^3) = false) →
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    let product := R.originalRosterGraphGatedSliceProduct r copies u dec a
    let selected := R.originalRosterTerminalByLeaf
    let G := (N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)).submatrix id
      (Prod.fst : ((cvqcPrivate6_Selected v d jobs → Bool) × Unit) → (cvqcPrivate6_Selected v d jobs → Bool))
    (∀ (hd : pass dec), keep (strict.symm ⟨dec,hd⟩) →
      ∀ l : PreparationRosterLeaf d jobs, l ∉ R.originalRosterGraphRecordBad marks r.pauli →
        ∃ c : ℂ, product.1 l.1 l.2 =
          c • (jobs[l.1.val]'l.1.isLt).plainResourceColumn v (R.originalJobSecret l.1) π) →
    OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      (protocolCoinPrecision μ) (physicalBase x).length actualRounds observe product.1
      (R.originalRosterGraphCCZFault marks r.pauli) (R.originalRosterGraphFourFault marks r.pauli) product.2 G (r.recordedTensorGatedClearMass copies selected keep u dec a)
      (r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1

/-- The original gated source graph slice has zero output or enters
its exact physical original Four and CCZ start families. The original
local clear marginal bounds each decoration coefficient. -/
theorem protocolNativeOriginalGraph_gatedSlice_weightedStartSum
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) (slots : cvqcPrivate6_Slots lam C) (hDepth : 0 < cvqcPrivate6_D lam C)
    (hPhysical : ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b)
      (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := family) (split := split) (tracks := tracks) lam C P reference slots hDepth) :
    ProtocolNativeOriginalGraphGatedStartSumSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (bank := bank) (retained := retained) (family := family) (split := split) (tracks := tracks) (Ref := Ref)
      (J := J) (Q := Q) (base := base) (ambient := ambient) (sourceRounds := sourceRounds)
      (gates := gates) (reports := reports) (bits := bits) (K := K) (cap := cap) (start := start) (keys := keys)
      lam C P reference slots hDepth := by
  unfold ProtocolNativeOriginalGraphGatedStartSumSpec
  intro x μ v d jobs π tapes plans Ref' setup actualRounds hFour hPrior hTarget hFrontPass hPriorPass hClock hNext observe hObserver
    R r copies cipher keep u N dec a z marks hMarks hLow pass strict product selected G hClean
  apply hObserver.elim
  · intro hObserverZero
    unfold OriginalGraphActualFourStartSum
    apply Or.inl
    simp only [MBQCOriginalRankedGraphRecord.recordedTensorGatedSlice,hObserverZero,LinearMap.zero_apply,
      Finset.sum_const_zero,smul_zero,ite_self,dite_eq_ite]
  · intro hObserved
    by_cases hd : pass dec
    · by_cases hk : keep (strict.symm ⟨dec,hd⟩)
      · have hRead := protocolNativeOriginalGraph_gatedSlice_fourUniform_onLow (S := S) (b := b) (front := front)
          (beforeCCZ := beforeCCZ) (prior := prior) (V := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset)
          (physicalBase := physicalBase) (family := family) lam C P reference hFour hPrior hTarget observe hObserved
          R r copies cipher keep u N dec a z marks hMarks hLow hd hk (hClean hd hk)
        have hMass := R.originalRosterGraphRecordedGatedSlice_clearMass r copies keep u dec a hd hk
        let fault := R.originalRosterGraphCCZFault marks r.pauli
        have hCCZ (i : Fin (cczRootJobIndices jobs).length) (l : Fin (14^d)) (hf : fault i l = false) :
            let j := originalCCZRosterJobIndex jobs i
            ∃ c : ℂ, product.1 j (originalCCZRosterLeafIndex d i l) =
              c • (jobs[j.val]'j.isLt).plainResourceColumn v ((secrets tapes).getD j.val false) π := by
          intro j
          have hSecret : (secrets tapes).getD j.val false = R.originalJobSecret j := by
            have hLength : (secrets tapes).length = jobs.length :=
              (List.length_map (fun w : Str => w.getD 0 false)).trans R.rows.symm
            exact List.getD_eq_getElem _ _ (hLength.symm ▸ j.isLt)
          rw [hSecret]
          exact R.originalRosterGraphCCZFault_clean marks r.pauli product.1 (hClean hd hk) i l hf
        have hResult := hPhysical hPrior hTarget hFrontPass hPriorPass hClock hNext observe product.1 fault
          product.2 G hCCZ (R.originalRosterGraphFourFault marks r.pauli) hRead.2
        have hTransport := congrArg₂ (fun (mass : ℝ) (output : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) =>
          OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
            (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
            (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
            (protocolCoinPrecision μ) (physicalBase x).length actualRounds observe product.1 fault
            (R.originalRosterGraphFourFault marks r.pauli) product.2 G mass output) hMass.symm hRead.1.symm
        exact hTransport.mp hResult
      · unfold OriginalGraphActualFourStartSum
        apply Or.inl
        have h := R.originalRosterGraphRecordedGatedSlice_product r copies cipher keep observe u N dec a z
        dsimp only at h
        refine h.trans ?_
        have hd' : mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count dec := hd
        have hk' : ¬ keep ((mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count).symm ⟨dec,hd'⟩) := hk
        exact (dif_pos hd').trans (if_neg hk')
    · unfold OriginalGraphActualFourStartSum
      apply Or.inl
      have h := R.originalRosterGraphRecordedGatedSlice_product r copies cipher keep observe u N dec a z
      dsimp only at h
      refine h.trans ?_
      exact dif_neg hd

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineProfileCanonicalReference


set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 12100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- The positive reference on a shared rank-profile cell is the same
original reference on the representative mode book and graph width.
This is the same data transport used for its signed literal reader. -/
theorem nativeSourcePristineGraphReferenceReader_originalChart {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N K m m' : ℕ}
    (hK : K = p.side*p.side) (hModes : p.modes.length = K) (hSize : m ≤ p.side*p.side) (hm : m = m')
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook (S := S) P p (N' := N) rfl hm hK hSize
      p.modes hModes cipher reference T f cell
    let mark := nativeSourceCastFamily hModes.symm T f
    cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes (cipher N) reference anchor T f right) =
      actual.eval (nativeSourcePristineGraphReferenceReader P {p with modes := p.modes} N p.modes.length m'
        (hModes.trans hK) (hm ▸ hSize) rfl (cipher N) reference anchor mark.1 mark.2 right) := by
  intro actual mark
  cases hm
  cases hModes
  rfl

/-- The actual original attempt count and prefix width give the
same reference as the shared representative cell. The source defect
factor keeps the same exact marked cardinality. -/
theorem nativeSourcePristineGraphReferenceReader_originalBook {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hK : K = p.side*p.side) (hModes : p.modes.length = K) (hSize : m ≤ p.side*p.side) (hm : m = m')
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (anchor : ∀ n, Fin n → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize
      p.modes hModes cipher reference T f cell
    let mark := nativeSourceCastFamily hModes.symm T f
    mark.1.card = T.card ∧
      cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes (cipher N) reference (anchor N) T f right) =
        actual.eval (nativeSourcePristineGraphReferenceReader P {p with modes := p.modes} N' p.modes.length m'
          (hModes.trans hK) (hm ▸ hSize) rfl (cipher N') reference (anchor N') mark.1 mark.2 right) := by
  intro actual mark
  subst N'
  refine ⟨?_,nativeSourcePristineGraphReferenceReader_originalChart P p hK hModes hSize hm cipher reference (anchor N) T f right cell⟩
  cases hModes
  rfl

/-- A per-frame physical diagonal budget from the original first-axis
reference applies to the packed profile cell with the same weight. -/
theorem nativeSourcePristineGraphReferenceReader_bound_originalChart {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N K m m' : ℕ}
    (hK : K = p.side*p.side) (hModes : p.modes.length = K) (hSize : m ≤ p.side*p.side) (hm : m = m')
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (mass weight : ℝ) :
    let actual := nativeSourcePristineGraphRawCell_originalBook (S := S) P p (N' := N) rfl hm hK hSize
      p.modes hModes cipher reference T f cell
    let mark := nativeSourceCastFamily hModes.symm T f
    mass ≤ weight * actual.eval (nativeSourcePristineGraphReferenceReader P {p with modes := p.modes} N p.modes.length m'
      (hModes.trans hK) (hm ▸ hSize) rfl (cipher N) reference anchor mark.1 mark.2 right) →
    mass ≤ weight * cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes
      (cipher N) reference anchor T f right) := by
  intro actual mark h
  exact h.trans_eq (congrArg (weight * ·)
    (nativeSourcePristineGraphReferenceReader_originalChart P p hK hModes hSize hm cipher reference anchor T f right cell).symm)

/-- The original positive reference remains nonnegative when read on
one packed profile cell, including cells that fail the source score. -/
theorem nativeSourcePristineGraphReferenceReader_cell_nonneg {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (right : Bool)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    0 ≤ cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right) := by
  rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
  exact nativeSourcePristineGraphReferenceReader_nonneg P p N K m hK hSize hModes cipher reference anchor T f right
    bg full outside raw outTags unchecked tail s tags

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedFrameMean


set_option autoImplicit false
set_option maxHeartbeats 650000
set_option cleanup.letToHave false
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry
  protocolCoinPrecision protocolScale protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate8_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate8_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate8_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate8_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- Change to the same supported frame pairs before averaging an
original roster's contribution to the common public record. -/
theorem graphRecordedFrameMean_rankedFramePairs {V F G U B I A T Y : Type*}
    [Fintype V] [Fintype F] [Fintype G] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (profile : V → Prop)
    (read : V → Y) (row : V → F → G → U → B → I → A → T → Y)
    (hRead : ∀ v, profile v → read v = ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass (row v f g)) :
    (Fintype.card V : ℝ)⁻¹ • (∑ v : V, if profile v then read v else 0) =
      ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass fun u a i θ τ =>
        (Fintype.card V : ℝ)⁻¹ • ∑ v : V, if profile v then row v f g u a i θ τ else 0 := by
  let pair (v : V) (fg : F × G) := graphRecordedFrameMean scale pass (row v fg.1 fg.2)
  have hGuard (v : V) : (if profile v then read v else 0) =
      ∑ fg : F × G, if profile v then pair v fg else 0 := by
    by_cases h : profile v
    · simp only [if_pos h,Fintype.sum_prod_type,pair]
      exact hRead v h
    · simp only [if_neg h,Finset.sum_const_zero]
  simp only [hGuard]
  rw [Finset.sum_comm,Finset.smul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
    graphRecordedFrameMean_rankedRoster scale pass profile (fun v => row v f g)

/-- At one common raw source cell, every actual roster contributes its
literal recorded graph frame sum on the admitted mode profile. The
rank average keeps its original denominator and goes inside each
physical frame mean on the common Bell and graph record. -/
theorem protocolNativePristineRankedProfileRawReader_frameMeans {S : QFHEScheme} {F G U B I A Q : Type*}
    [Fintype F] [Fintype G] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    (front prior V : ClassicalVerifier) (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (P : Prover) (suffixCap boundary : ℕ) (p : RSPPublicSetup) [NeZero p.side]
    (hK : cvqcPrivate8_K lam C = p.side*p.side) (hSize : cvqcPrivate8_M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (cvqcPrivate8_K lam C))) (family : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cvqcPrivate8_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool)
    (profile : Fin T.card → Bool) (scale : ℝ) (pass : B → Prop)
    (row : cvqcPrivate8_Roster lam C → F → G → U → B → I → A → Q → Qubits width → ℂ) :
    let N := rspAttemptCount p.calibration (cvqcPrivate8_K lam C) p.defect
    let admitted (r : cvqcPrivate8_Roster lam C) := protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile
    let single := protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T family majority q word neg
    let complete := protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T family majority q word neg profile
    ∀ (cell : NativeSourcePristineGraphRawCell (S := S) P p N (cvqcPrivate8_K lam C) (cvqcPrivate8_M lam C) hK hSize (fun _ => default) reference T family),
    (∀ r, admitted r → cell.eval (single r) = ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass (row r f g)) →
    cell.eval complete = ∑ f : F, ∑ g : G, graphRecordedFrameMean scale pass (fun u a i θ τ =>
      (Fintype.card (cvqcPrivate8_Roster lam C) : ℝ)⁻¹ • ∑ r : cvqcPrivate8_Roster lam C, if admitted r then row r f g u a i θ τ else 0) := by
  intro N admitted single complete cell hRead
  let Raw := NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
    P p N (cvqcPrivate8_K lam C) (cvqcPrivate8_M lam C) hK hSize (fun _ => default) reference T family
  let value (read : Raw) : Qubits width → ℂ := cell.eval read
  let d := (Fintype.card (cvqcPrivate8_Roster lam C) : ℂ)⁻¹
  have hMean : cell.eval complete =
      (Fintype.card (cvqcPrivate8_Roster lam C) : ℂ)⁻¹ • ∑ r : cvqcPrivate8_Roster lam C, if admitted r then cell.eval (single r) else 0 := by
    let average : Raw := fun bg full outside raw outTags unchecked tail s tags =>
      d • ∑ r : cvqcPrivate8_Roster lam C, if admitted r then single r bg full outside raw outTags unchecked tail s tags else 0
    have hReader : complete = average := by
      funext bg full outside raw outTags unchecked tail s tags
      dsimp only [complete,average]
      delta protocolNativePristineRankedProfileRawReader
      apply congrArg (d • ·)
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : admitted r
      · rw [if_pos h]
      · rw [if_neg h]
    have hDistribute : value average = d • ∑ r : cvqcPrivate8_Roster lam C, if admitted r then value (single r) else 0 := by
      rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
      dsimp only [value,average]
      delta NativeSourcePristineGraphRawCell.eval
      rfl
    exact (congrArg value hReader).trans hDistribute
  have hAction (x : Qubits width → ℂ) : (Fintype.card (cvqcPrivate8_Roster lam C) : ℂ)⁻¹ • x =
      (Fintype.card (cvqcPrivate8_Roster lam C) : ℝ)⁻¹ • x := by
    ext o
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hMean,hAction]
  have hFinal := graphRecordedFrameMean_rankedFramePairs scale pass admitted (fun r => cell.eval (single r)) row hRead
  refine Eq.trans ?_ (hFinal.trans ?_)
  · apply congrArg ((Fintype.card (cvqcPrivate8_Roster lam C) : ℝ)⁻¹ • ·)
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : admitted r
    · simp only [if_pos h]
    · simp only [if_neg h]
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    apply congrArg (graphRecordedFrameMean scale pass)
    funext u a i θ τ
    apply congrArg ((Fintype.card (cvqcPrivate8_Roster lam C) : ℝ)⁻¹ • ·)
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : admitted v
    · simp only [if_pos h]
    · simp only [if_neg h]

end QSampVerif.HNTest.NativeMeasurement

end


