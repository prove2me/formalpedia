-- Prove2me | Definitions.hex_9d.hex_a6.Def_CVQC_FourState_7cca915d2a
-- name    : CVQC_FourState_7cca915d2a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:48:32.161573+00:00
-- url     : https://prove2.me/theorems/9da60bd7-72a8-5d7e-a845-0ef7687d7f77
-- title:
--   Four Distillation Base
-- statement:
--   - **Four Distillation Base.** The actual message cap retains the entire reveal and the full Eval command and report words on the original preparation core.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourDistillationBase](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationBase.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationBase.lean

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

import Definitions.hex_54.hex_54.Def_CVQC_FourState_435dd06f91
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9



set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram UnaryTupleArithmetic

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes
attribute [local irreducible] protocolPreparationFrontProver protocolPreparationFrontSchedule routedComputationBase

/-- The actual message cap retains the entire reveal and the full Eval
command and report words on the original preparation core. -/
def ProtocolSharedEvalFits (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) : Prop :=
  ∀ lam C,
    let cap := V.msgBound (commonInput lam C)
    protocolPreparationRevealCap lam C ≤ cap ∧
    sharedEvalInputSize (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) ≤ cap ∧
    protocolFourReportSlots lam C ≤ cap

theorem ProtocolSharedEvalFits.takeProgram {V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    (hCap : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit)
    (E : EvalCircuit) (hFit : E.N ≤ (Pprep lam C).n) :
    let msg := NativeProgramEncoding.evalProgram (Pprep lam C).n (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) E hFit
    msg.take (V.msgBound (commonInput lam C)) = msg := by
  intro msg
  apply List.take_of_length_le
  exact (evalProgram_inputLength _ _ _ _ _).le.trans (hCap lam C).2.1

theorem ProtocolSharedEvalFits.takeReport {V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    (hCap : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (report : Str)
    (hReport : report.length ≤ protocolFourReportSlots lam C) :
    report.take (V.msgBound (commonInput lam C)) = report :=
  List.take_of_length_le (hReport.trans (hCap lam C).2.2)

/-- The honest source and routed Bell compilers used by the actual
preparation prover, with their computation registers on the same physical
base as the later authentication handoff. -/
def ProtocolHonestPreparationImplementation (S : QFHEScheme) (family : ℕ → TargetCircuit → PublicSource)
    (Pprep : ℕ → TargetCircuit → Prover) (physicalBase : Str → Str) : Prop :=
  ∃ (sourceFn tagFn : Str → Str)
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn)
    (T : TM2ComputableInPolyTime (id : Str → Str) id tagFn)
    (sourceAlphabet : ∀ k, Fintype (B.tm.Γ k)) (tagAlphabet : ∀ k, Fintype (T.tm.Γ k)),
    letI := sourceAlphabet
    letI := tagAlphabet
    SourceCompilerCorrect S sourceFn ∧ RoutedTagCompilerCorrect tagFn ∧
    ∃ hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit,
      Pprep = protocolPreparationFrontProver B T family hCircuit ∧
      ∀ lam C, physicalBase (commonInput lam C) =
        unary (routedComputationBase T.toTM2ComputableAux (protocolPreparationFrontSchedule B T family hCircuit lam C))

/-- The original common geometry and private preparation handoff. -/
structure ProtocolFourDistillationBaseData (S : QFHEScheme) (b : ℕ) where
  front : ClassicalVerifier
  Pprep : ℕ → TargetCircuit → Prover
  setup : Str → Str
  offset : Str → Str
  config : Str → Str
  source : Str → Str
  suffix : Str → Str
  geometry : Str → Str
  physicalBase : Str → Str
  sizes : Str → Str
  reveal : Str → Str
  bank : Str → Str
  context : Str → Str
  bounds : Str → Str
  family : ℕ → TargetCircuit → PublicSource
  frontPPT : front.IsPPT
  prepQPT : IsQPTProver Pprep
  frontSpec : ProtocolPreparationFrontSpec S b suffix front setup offset config source family
  prepComplete : ∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
    S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
    ProtocolPreparationCompleteBound front Pprep lam C ε
  messageFits : ProtocolSharedEvalFits front Pprep
  geometryPPT : PolyTimeComputable geometry
  basePPT : PolyTimeComputable physicalBase
  sizesPPT : PolyTimeComputable sizes
  revealPPT : PolyTimeComputable reveal
  bankPPT : PolyTimeComputable bank
  contextPPT : PolyTimeComputable context
  boundsPPT : PolyTimeComputable bounds
  handoff : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank
  publicParameters : ∀ lam C, let x := commonInput lam C
        (Pprep lam C).steps.length = front.rounds x ∧
        sizes x = input (![ (Pprep lam C).n,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
          protocolFourDistillationRounds lam C] : Fin 4 → ℕ) ∧
        bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] ∧
        geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) ∧
        physicalBase x = unary (physicalBase x).length ∧
        ∀ tape, (physicalBase x).length+
          mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape) ≤ (Pprep lam C).n
  revealExact : ∀ lam C tape, let x := commonInput lam C
        reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape
  contextExact : ∀ (V : ClassicalVerifier) lam C tape tr (perm : Str) (roster : List Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let first := (offset x).length
        let view := V.view x tape tr
        offset x = unary first → bank view = tup [perm,tup roster] →
        context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
          tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun bit => [bit])]
  preparationImplementation : ProtocolHonestPreparationImplementation S family Pprep physicalBase

/-- The accepted original preparation prover and verifier provide one
unchanged public core, exact private handoff, and the shared Eval sizes. -/
theorem protocolFourDistillationBase {S : QFHEScheme} (hS : S.Efficient) (b : ℕ) :
    Nonempty (ProtocolFourDistillationBaseData S b) := by
  obtain ⟨family,source,hSource,hs⟩ := protocolSourcePublicFamily hS b
  have hCircuit (lam : ℕ) (C : TargetCircuit) : (family lam C).circuit = sourceCircuit := (hs lam C).2.1
  have hSerialize (lam : ℕ) (C : TargetCircuit) : source (commonInput lam C) = (family lam C).serialInput := (hs lam C).1
  obtain ⟨sourceFn,tagFn,B,T,sourceAlphabet,tagAlphabet,hCompiler,hTag,hPrep⟩ :=
    protocolPreparationFrontProver_exists hS family hCircuit hSource hSerialize
  let _ : ∀ k, Fintype (B.tm.Γ k) := sourceAlphabet
  let _ : ∀ k, Fintype (T.tm.Γ k) := tagAlphabet
  let prep := protocolPreparationFrontProver B T family hCircuit
  let core (lam : ℕ) (C : TargetCircuit) := (prep lam C).n
  obtain ⟨layout,hLayout,hl⟩ := protocolPreparationFrontLayout_polytime B T family hCircuit hSource hSerialize
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  have hFirstAt (a b : Str) : field 0 (tup [a,b]) = a := hF 0 ![a,b]
  have hSecondAt (a b : Str) : field 1 (tup [a,b]) = b := hF 1 ![a,b]
  let width := field 0 ∘ layout
  let base := field 1 ∘ layout
  have hWidth : PolyTimeComputable width := (hField 0).comp hLayout
  have hBase : PolyTimeComputable base := (hField 1).comp hLayout
  have hCore (lam : ℕ) (C : TargetCircuit) : width (commonInput lam C) = unary (core lam C) := by
    change field 0 (layout (commonInput lam C)) = _
    rw [hl]
    exact hFirstAt _ _
  have hBaseAt (lam : ℕ) (C : TargetCircuit) : base (commonInput lam C) =
      unary (routedComputationBase T.toTM2ComputableAux (protocolPreparationFrontSchedule B T family hCircuit lam C)) := by
    change field 1 (layout (commonInput lam C)) = _
    rw [hl]
    exact hSecondAt _ _
  obtain ⟨suffix,hSuffix,hSuffixAt⟩ := protocolFourDistillationSuffixCap_polytime core hWidth hCore
  obtain ⟨front,setup,offset,config,hFront,hSetup,hOffset,hConfig,hFrontSpec⟩ :=
    protocolPreparationFrontVerifierFromSource hS b family hSource hs hSuffix
  obtain ⟨geo,hGeo,hGeoAt⟩ := protocolPreparationGeometry_polytime
  obtain ⟨bank,hBank,hAuth⟩ := protocolAuthenticatedHandoff_polytime hS hConfig hGeo hOffset hBase
  obtain ⟨context,hContext,hCtx⟩ := protocolFourDistillationContextFromView_polytime hOffset hBank
  obtain ⟨reveal,hReveal,hr⟩ := fourDistillationRevealFromTape_polytime hOffset
  obtain ⟨sizes,hSizes,hSizesAt⟩ := protocolFourDistillationSizes_polytime core hWidth hCore
  choose dim hDim hD using (fun j : Fin 4 => tupField_polytime j)
  let bounds (w : Str) := tup [dim 0 (sizes w),dim 1 (sizes w),dim 2 (sizes w)]
  have hBounds : PolyTimeComputable bounds := by
    apply tuple_polytime [dim 0 ∘ sizes,dim 1 ∘ sizes,dim 2 ∘ sizes]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact (hDim _).comp hSizes
  have hBoundsAt (lam : ℕ) (C : TargetCircuit) : bounds (commonInput lam C) =
      tup [unary (prep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] := by
    let a : Fin 4 → ℕ := ![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
      protocolFourDistillationRounds lam C]
    change tup [dim 0 (sizes (commonInput lam C)),dim 1 (sizes (commonInput lam C)),dim 2 (sizes (commonInput lam C))] = _
    rw [hSizesAt,show dim 0 (input a) = unary (a 0) from hD 0 (unary ∘ a),
      show dim 1 (input a) = unary (a 1) from hD 1 (unary ∘ a),
      show dim 2 (input a) = unary (a 2) from hD 2 (unary ∘ a)]
    rfl
  have hPrepRounds (lam : ℕ) (C : TargetCircuit) : (prep lam C).steps.length = front.rounds (commonInput lam C) := by
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length []
    have hGeo' : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
      protocolRosterPlansFromTape_geometry lam C (offset x).length []
    have h := protocolPreparationFrontProver_rounds B T family hCircuit b lam C (suffix x).length plans hGeo'
    exact h.trans ((hFrontSpec lam C []).2.2.2.2.2.2.1).symm
  have hFits : ProtocolSharedEvalFits front prep := by
    intro lam C cap
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length []
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    have hGeo' : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
      protocolRosterPlansFromTape_geometry lam C (offset x).length []
    have hCap : cap = p.messageCap := (hFrontSpec lam C []).2.2.2.2.2.2.2.2.1
    have hPub := protocolPreparationFrontSetup_cap (family lam C) b lam C (suffix x).length plans hGeo'
    have hLen := congrArg List.length (hSuffixAt lam C)
    simp only [unary,List.length_replicate] at hLen
    change (suffix x).length = protocolPreparationRevealCap lam C+
      sharedEvalInputSize (prep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)+
      protocolFourReportSlots lam C at hLen
    change p.messageCap = _ at hPub
    omega
  refine ⟨⟨front,prep,setup,offset,config,source,suffix,geo,base,sizes,reveal,bank,context,bounds,family,
    hFront,hPrep,hFrontSpec,protocolPreparationFront_complete hFrontSpec B T hCircuit hCompiler hTag,hFits,
    hGeo,hBase,hSizes,hReveal,hBank,hContext,hBounds,hAuth,?_,?_,?_,
    ⟨sourceFn,tagFn,B,T,sourceAlphabet,tagAlphabet,hCompiler,hTag,hCircuit,rfl,hBaseAt⟩⟩⟩
  · intro lam C x
    refine ⟨hPrepRounds lam C,hSizesAt lam C,hBoundsAt lam C,hGeoAt lam C,?_,?_⟩
    · rw [hBaseAt lam C]
      simp only [unary,List.length_replicate]
    · intro tape
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      have h := protocolPreparationFrontLayout_fits B T family hCircuit lam C plans
        (protocolRosterPlansFromTape_geometry lam C (offset x).length tape)
      rw [hBaseAt lam C]
      simpa only [unary,List.length_replicate] using h
  · intro lam C tape x
    have hOff := (hFrontSpec lam C tape).2.2.2.2.1
    have hLen := congrArg List.length hOff
    rw [unary,List.length_replicate] at hLen
    exact hr lam C tape (offset x).length (hOff.trans (congrArg unary hLen.symm))
  · intro V lam C tape tr perm roster x μ v depth first view hOff hBank'
    exact hCtx V lam C tape perm tr roster hOff hBank'

end QSampVerif.HNTest.NativeMeasurement


