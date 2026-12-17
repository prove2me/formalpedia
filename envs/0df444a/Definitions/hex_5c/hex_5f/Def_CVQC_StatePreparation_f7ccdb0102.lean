-- Prove2me | Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
-- name    : CVQC_StatePreparation_f7ccdb0102
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:24:48.113546+00:00
-- url     : https://prove2.me/theorems/5c5f94e9-207d-5d0f-bca1-d417942b3783
-- title:
--   RSP Private Plan Setup
-- statement:
--   - **RSP Private Plan Setup.** The source's requested axes come from the very same private plan records that the verifier uses in the later edge and terminal phases.
--   - **RSP Public Front Geometry.** Public geometry determines a reference normalization used solely for source dimensions and sizes. Private source requests still use the actual modes.
--   - **RSP Prepared MBQC Input.** Build one private replay input for the edge, terminal, and trap phases. The first source rounds of the unchanged transcript determine the initial keys.
--   - **RSPMBQC Front Input.** Public geometry determines the edge and downgrade boundary. The private plan and its separate key and mask tapes stay inside the view.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPPrivatePlanSetup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPrivatePlanSetup.lean), [Lem_QSampVerif_RSPPublicFrontGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPublicFrontGeometry.lean), [Lem_QSampVerif_RSPPreparedMBQCInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedMBQCInput.lean), [Lem_QSampVerif_RSPMBQCFrontInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCFrontInput.lean), [Lem_QSampVerif_RSPPreparedMBQCFinish](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedMBQCFinish.lean), [Lem_QSampVerif_RSPMBQCFrontAccept](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCFrontAccept.lean), [Lem_QSampVerif_RSPMBQCViewProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCViewProgram.lean), [Lem_QSampVerif_RSPAcceptedTerminalBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAcceptedTerminalBank.lean), [Lem_QSampVerif_RSPCompactMBQCPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCompactMBQCPlacement.lean), [Lem_QSampVerif_RSPMBQCStageDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCStageDispatch.lean), [Lem_QSampVerif_RSPPreparedMBQCSweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedMBQCSweep.lean), [Lem_QSampVerif_RSPMBQCFrontNext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCFrontNext.lean), [Lem_QSampVerif_RSPFrontPublicBounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFrontPublicBounds.lean), [Lem_QSampVerif_RSPFrontClassicalVerifier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFrontClassicalVerifier.lean), [Lem_QSampVerif_RSPLoggedPreparedMBQCInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPLoggedPreparedMBQCInput.lean), [Lem_QSampVerif_RSPLoggedLabelCongruence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPLoggedLabelCongruence.lean), [Lem_QSampVerif_RSPSyntheticPreparedLog](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSyntheticPreparedLog.lean), [Lem_QSampVerif_RSPPreparedSourceHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPreparedSourceHistory.lean), [Lem_QSampVerif_RSPSyntheticAdviceSelection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSyntheticAdviceSelection.lean), [Lem_QSampVerif_RSPSyntheticViewProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSyntheticViewProgram.lean), [Lem_QSampVerif_RSPProtectedSyntheticCallbacks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPProtectedSyntheticCallbacks.lean), [Lem_QSampVerif_RSPTagUntestedLog](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagUntestedLog.lean), [Lem_QSampVerif_RSPCheckedTagLog](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCheckedTagLog.lean), [Lem_QSampVerif_RSPSyntheticAttemptRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSyntheticAttemptRows.lean), [Lem_QSampVerif_RSPSyntheticNativeRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPSyntheticNativeRequest.lean), [Lem_QSampVerif_RSPRetainedModeCompatibility](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedModeCompatibility.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPrivatePlanSetup.lean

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

import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPrivatePlanSetup


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate1_privatePlanShapes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCCopyPlan, f (tup (plans.map MBQCCopyPlan.encode)) =
      tup ((plans.map MBQCCopyPlan.shape).map RSPCopyShape.encode) := by
  obtain ⟨shape,hShape,hs⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hShape)
  refine ⟨f,hf,?_⟩
  intro plans
  have hp (p : MBQCCopyPlan) : shape p.encode = p.shape.encode := hs ![p.shape.encode,
    tup (p.angles.map fun a => List.ofFn (MBQCPadWord.phaseBits a))]
  rw [h,List.flatMap_map]
  simp only [Function.comp_apply,hp,tup,List.map_map,List.flatMap_map,Function.comp_def]

/-- The source's requested axes come from the very same private plan
records that the verifier uses in the later edge and terminal phases. -/
theorem rspSetupFromPrivatePlans_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (plans.map MBQCCopyPlan.encode),code]) =
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code).encode := by
  obtain ⟨shape,hShape,hs⟩ := cvqcPrivate1_privatePlanShapes_polytime
  obtain ⟨setup,hSetup,hp⟩ := rspSetupFromCopies_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let args := [field 0,field 1,field 2,field 3,field 4,field 5,shape ∘ field 6,field 7]
  have hArgs : PolyTimeComputable (fun w => tup (args.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hShape.comp (hField 6)
    · exact hField 7
  refine ⟨fun w => setup (tup (args.map fun g => g w)),hSetup.comp hArgs,?_⟩
  intro C₀ d κ depth bits cap plans code
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (plans.map MBQCCopyPlan.encode),code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  change setup (tup (args.map fun g => g w)) = _
  simp only [args,List.map_cons,List.map_nil,Function.comp_apply,hA]
  change setup (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,shape (tup (plans.map MBQCCopyPlan.encode)),code]) = _
  rw [hs,hp]

/-- Public source lengths are computed from the normalization of the
source settings. Only sizes, rather than the private requested axes, are
needed to set the transcript and random-tape boundaries. -/
theorem rspPrivatePlanSourceLengths_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ p : RSPPublicSetup, f p.encode = tup [unary (2*rspAttemptCount p.calibration p.modes.length p.defect+1),
        unary (rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits)] := by
  obtain ⟨numbers,hNumbers,hn⟩ := tupField_polytime (0 : Fin 5)
  obtain ⟨bits,hBits,hb⟩ := rspSourceCoinLen_program hS
  let fields : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2]
  have hf (i : Fin 3) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨rounds,hRounds,hr⟩ := reindex rspAttemptRounds_program fields hf
  refine ⟨fun w => tup [rounds (numbers w),bits (numbers w)],
    (hRounds.comp hNumbers).tup2 (hBits.comp hNumbers),?_⟩
  intro p
  change tup [rounds (numbers p.encode),bits (numbers p.encode)] = _
  rw [show numbers p.encode = input p.numerals from hn p.fields,hr,hb]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPublicFrontGeometry


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Public geometry determines a reference normalization used solely for
source dimensions and sizes. Private source requests still use the actual modes. -/
def rspSetupFromPublicGeometry (C₀ d κ depth bits cap : ℕ) (ds : List MBQCDimensions) (code : Str) : RSPPublicSetup :=
  rspSetupFromModes C₀ d κ depth bits cap (List.replicate (ds.map MBQCDimensions.vertices).sum .computational) code

theorem rspSetupFromPublicGeometry_sameSizes (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str) :
    let publicSetup := rspSetupFromPublicGeometry C₀ d κ depth bits cap (plans.map MBQCCopyPlan.dimensions) code
    let privateSetup := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
    publicSetup.side = privateSetup.side ∧ publicSetup.numerals = privateSetup.numerals := by
  intro publicSetup privateSetup
  have hLen : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
    rw [mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hPad : publicSetup.modes.length = privateSetup.modes.length := by
    simp only [publicSetup,privateSetup,rspSetupFromPublicGeometry,rspSetupFromModes,rspPaddedModes_length,List.length_replicate,hLen,mbqcPlanVertices]
  constructor
  · simp only [publicSetup,privateSetup,rspSetupFromPublicGeometry,rspSetupFromModes,List.length_replicate,hLen,mbqcPlanVertices]
  · ext i
    fin_cases i <;> first | exact hPad | rfl

theorem rspSetupFromPublicGeometry_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (ds : List MBQCDimensions) (code : Str),
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]) =
        (rspSetupFromPublicGeometry C₀ d κ depth bits cap ds code).encode := by
  obtain ⟨totals,hTotals,ht⟩ := mbqcCopyTotals_polytime
  obtain ⟨area,hArea,ha⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromModes_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let computational := StringTransducers.rewriteBits [] [] (fun _ => [false])
  have hComputational : PolyTimeComputable computational := StringTransducers.rewriteBits_polytime ..
  let modes := computational ∘ area ∘ totals ∘ field 6
  have hModes : PolyTimeComputable modes := hComputational.comp (hArea.comp (hTotals.comp (hField 6)))
  let args := [field 0,field 1,field 2,field 3,field 4,field 5,modes,field 7]
  have hArgs : PolyTimeComputable (fun w => tup (args.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hModes
    · exact hField 7
  refine ⟨fun w => setup (tup (args.map fun g => g w)),hSetup.comp hArgs,?_⟩
  intro C₀ d κ depth bits cap ds code
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  let m := (ds.map MBQCDimensions.vertices).sum
  have hM : area (totals (field 6 w)) = unary m := by
    rw [show field 6 w = tup (ds.map MBQCDimensions.code) from hA 6,ht ds]
    exact ha ![unary m,unary ((ds.map MBQCDimensions.edgeRounds).sum),unary ((ds.map MBQCDimensions.terminalRounds).sum),
      unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hZero (i : ℕ) : computational (unary i) = rspModeWord (List.replicate i .computational) := by
    simp only [computational,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil,rspModeWord,List.map_replicate]
    change List.flatMap (fun _ : Bool => [false]) (List.replicate i true) = List.replicate i false
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.singleton_append,ih]
  have hModesEq : modes w = rspModeWord (List.replicate m .computational) := by
    change computational (area (totals (field 6 w))) = _
    rw [hM,hZero]
  change setup (tup (args.map fun g => g w)) = _
  simp only [args,List.map_cons,List.map_nil,hA,hModesEq]
  exact hs C₀ d κ depth bits cap (List.replicate m .computational) code

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedMBQCInput


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

def rspMBQCKeyList (log : RSPAttemptLog) (m : ℕ) (tape : Str) : List Key :=
  (List.range m).map fun i => rspInitialPadKeyOfCoins
    ((log.retained.reverse.map rspComputationLabel).getD i (.computational false)) (rspInitialPadSeedAt tape i)

def rspPreparedMBQCInput (sourceRounds first m : ℕ) (keyTape maskTape view : Str) (plans : List MBQCCopyPlan) : Str :=
  tup [unary sourceRounds,unary first,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode)]

/-- Build one private replay input for the edge, terminal, and trap phases.
The first source rounds of the unchanged transcript determine the initial keys. -/
theorem rspPreparedMBQCInput_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds first m : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        setup (V.view x tape past) = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        f (rspPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans) =
          mbqcSweepInput first (mbqcVerifierCopies 0 0 sourceRounds plans) (rspMBQCKeyList log m keyTape)
            maskTape (V.view x tape tr) (mbqcPlanModeTable plans) := by
  obtain ⟨keys,hKeys,hk⟩ := rspMBQCKeysFromView_polytime hS hSetup
  obtain ⟨copies,hCopies,hc⟩ := mbqcVerifierCopies_polytime
  obtain ⟨modes,hModes,hm⟩ := mbqcPlanModeTable_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let keyInput (w : Str) := tup [field 0 w,field 2 w,field 3 w,field 5 w]
  have hKeyInput : PolyTimeComputable keyInput := by
    apply tuple_polytime [field 0,field 2,field 3,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> apply hField
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let copiesInput (w : Str) := tup [zero w,zero w,field 0 w,field 6 w]
  have hCopiesInput : PolyTimeComputable copiesInput := by
    apply tuple_polytime [zero,zero,field 0,field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hZero
    · exact hZero
    · exact hField 0
    · exact hField 6
  let f (w : Str) := tup [field 1 w,copies (copiesInput w),keys (keyInput w),field 4 w,field 5 w,modes (field 6 w)]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [field 1,copies ∘ copiesInput,keys ∘ keyInput,field 4,field 5,modes ∘ field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hCopies.comp hCopiesInput
    · exact hKeys.comp hKeyInput
    · exact hField 4
    · exact hField 5
    · exact hModes.comp (hField 6)
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds first m p plans past log hp hValid hM hKept
  let view := V.view x tape tr
  let encoded := tup (plans.map MBQCCopyPlan.encode)
  let a : Fin 7 → Str := ![unary sourceRounds,unary first,unary m,keyTape,maskTape,view,encoded]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hKeysEq : keys (keyInput w) = tup ((rspMBQCKeyList log m keyTape).map word) := by
    dsimp only [keyInput]
    rw [hA 0,hA 2,hA 3,hA 5]
    change keys (tup [unary sourceRounds,unary m,keyTape,view]) = _
    rw [hk V x tape keyTape tr sourceRounds m p hp hValid hM hKept]
    simp only [rspMBQCKeyList,rspInitialPadKeysWord,List.map_map,Function.comp_def]
    rfl
  have hCopiesEq : copies (copiesInput w) = tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code) := by
    dsimp only [copiesInput]
    rw [hA 0,hA 6,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    exact hc 0 0 sourceRounds plans
  change f w = _
  dsimp only [f,mbqcSweepInput]
  rw [hA 1,hCopiesEq,hKeysEq,hA 4,hA 5,hA 6]
  change tup [unary first,tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code),
    tup ((rspMBQCKeyList log m keyTape).map word),maskTape,view,modes encoded] = _
  rw [hm]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCFrontInput


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Public geometry determines the edge and downgrade boundary. The
private plan and its separate key and mask tapes stay inside the view. -/
theorem rspMBQCFrontInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (sourceRounds sourceBits : ℕ)
      (plans : List MBQCCopyPlan),
      let ds := plans.map MBQCCopyPlan.dimensions
      let m := mbqcPlanVertices plans
      let view := V.view x tape tr
      f (tup [unary sourceRounds,unary sourceBits,tup (ds.map MBQCDimensions.code),tup (plans.map MBQCCopyPlan.encode),view]) =
        rspPreparedMBQCInput sourceRounds (sourceRounds+mbqcPlanEdgeRounds plans) m
          (mbqcKeyTape tape sourceBits m) (mbqcMaskTape tape sourceBits m) view plans := by
  obtain ⟨measure,hMeasure,hm⟩ := mbqcCopyTotals_polytime
  obtain ⟨sourceTape,hSourceTape,ht⟩ := tupField_polytime (1 : Fin 3)
  obtain ⟨tapes,hTapes,hTs⟩ := mbqcPrivateTape_polytime
  obtain ⟨addRounds,hAddRounds,ha⟩ := add (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose count hCount hC using (fun j : Fin 4 => tupField_polytime j)
  choose key hKey hK using (fun j : Fin 2 => tupField_polytime j)
  let size (j : Fin 4) := count j ∘ measure ∘ field 2
  have hSize (j : Fin 4) : PolyTimeComputable (size j) := (hCount j).comp (hMeasure.comp (hField 2))
  let first (w : Str) := addRounds (tup [field 0 w,size 1 w])
  have hFirst : PolyTimeComputable first := hAddRounds.comp ((hField 0).tup2 (hSize 1))
  let tapeInput (w : Str) := tup [field 1 w,size 0 w,sourceTape (field 4 w)]
  have hTapeInput : PolyTimeComputable tapeInput := by
    apply tuple_polytime [field 1,size 0,sourceTape ∘ field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 1
    · exact hSize 0
    · exact hSourceTape.comp (hField 4)
  let privateTapes (j : Fin 2) := key j ∘ tapes ∘ tapeInput
  have hPrivateTapes (j : Fin 2) : PolyTimeComputable (privateTapes j) := (hKey j).comp (hTapes.comp hTapeInput)
  let f (w : Str) := tup [field 0 w,first w,size 0 w,privateTapes 0 w,privateTapes 1 w,field 4 w,field 3 w]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [field 0,first,size 0,privateTapes 0,privateTapes 1,field 4,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hFirst
    · exact hSize 0
    · exact hPrivateTapes 0
    · exact hPrivateTapes 1
    · exact hField 4
    · exact hField 3
  refine ⟨f,hf,?_⟩
  intro V x tape tr sourceRounds sourceBits plans ds m view
  let a : Fin 5 → Str := ![unary sourceRounds,unary sourceBits,tup (ds.map MBQCDimensions.code),
    tup (plans.map MBQCCopyPlan.encode),view]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  let d : Fin 4 → Str := ![unary m,unary (mbqcPlanEdgeRounds plans),unary ((ds.map MBQCDimensions.terminalRounds).sum),
    unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hS (j : Fin 4) : size j w = d j := by
    change count j (measure (field 2 w)) = _
    rw [show field 2 w = tup (ds.map MBQCDimensions.code) from hA 2,hm ds]
    exact hC j d
  have hStart : first w = unary (sourceRounds+mbqcPlanEdgeRounds plans) := by
    dsimp only [first]
    rw [hA 0,hS 1]
    exact ha ![sourceRounds,mbqcPlanEdgeRounds plans]
  have hTape : sourceTape (field 4 w) = tape := by
    rw [show field 4 w = view from hA 4]
    exact ht ![x,tape,tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])]
  let keys := mbqcKeyTape tape sourceBits m
  let masks := mbqcMaskTape tape sourceBits m
  have hTapes' (j : Fin 2) : privateTapes j w = (![keys,masks] : Fin 2 → Str) j := by
    change key j (tapes (tapeInput w)) = _
    dsimp only [tapeInput]
    rw [hA 1,hS 0,hTape]
    change key j (tapes (tup [unary sourceBits,unary m,tape])) = _
    rw [hTs sourceBits m tape]
    exact hK j ![keys,masks]
  change f w = _
  dsimp only [f,rspPreparedMBQCInput]
  rw [hA 0,hStart,hS 0,hTapes' 0,hTapes' 1,hA 4,hA 3]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedMBQCFinish


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Replay the terminal pad update in the chronological output bank. The
first two bits are sent and the last two represent the resulting Pauli key. -/
theorem rspPreparedTerminalRecord_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds + mbqcPlanEdgeRounds plans
        let sizes := copies.map MBQCVerifierCopy.terminalRounds
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        setup (V.view x tape past) = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        first ≤ tr.length → tr.length-first < sizes.sum →
        ∃ (i : Fin copies.length) (row : ℕ),
          mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) ∧
          let q := copies[i]
          let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
          f (rspPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans) =
            List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
              [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨finish,hFinish,hf⟩ := mbqcTerminalRecord_polytime
  refine ⟨finish ∘ prepare,hFinish.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m copies first sizes past log keys hSetupEq hValid hM hKept hFirst hWithin
  obtain ⟨j,hIndex,hRow⟩ := mbqcCopyAtRound_within hWithin
  let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
  let row := (mbqcCopyAtRound sizes (tr.length-first)).2
  have hIndexEq : mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) := Prod.ext hIndex rfl
  let q := copies[i]
  have hRowBound : row < q.terminalRounds := by
    change (mbqcCopyAtRound sizes (tr.length-first)).2 < (copies[i.val]'i.isLt).terminalRounds
    change (mbqcCopyAtRound sizes (tr.length-first)).2 < (copies.map MBQCVerifierCopy.terminalRounds)[j.val]'j.isLt at hRow
    rwa [List.getElem_map] at hRow
  have hCols : 0 < q.layout.columns := by
    by_contra! h
    simp [MBQCVerifierCopy.terminalRounds,show q.layout.columns = 0 by omega] at hRowBound
  have hRowLt : row < q.layout.rows := by
    simpa only [MBQCVerifierCopy.terminalRounds,if_pos hCols] using hRowBound
  have hq : q ∈ copies := List.getElem_mem i.isLt
  obtain ⟨hKeys,hPast⟩ := mbqcVerifierCopies_bounded sourceRounds plans q hq
  have hK : keys.length = m := by simp [keys,rspMBQCKeyList]
  have hFit : q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ keys.length := by
    rw [hK]
    exact hKeys
  refine ⟨i,row,hIndexEq,?_⟩
  change finish (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds first m p plans hSetupEq hValid hM hKept]
  exact hf first copies keys maskTape V x tape tr (mbqcPlanModeTable plans) i row hFirst hIndexEq hCols hRowLt hPast hFit

/-- Recompute all private trap decisions from the original transcript after
the edge phase, including when terminal and authenticated reports follow it. -/
theorem rspPreparedTrapFlags_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds + mbqcPlanEdgeRounds plans
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        setup (V.view x tape past) = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        (∀ q ∈ plans, q.Valid) → first ≤ tr.length →
        f (rspPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans) =
          copies.map (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns) := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨check,hCheck,hc⟩ := mbqcTrapSweepChecks_polytime
  refine ⟨check ∘ prepare,hCheck.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m copies first past log keys hSetupEq hValid hM hKept hPlan hFirst
  change check (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds first m p plans hSetupEq hValid hM hKept]
  apply hc first copies keys maskTape V x tape tr (mbqcPlanModeTable plans)
  · intro q hq r hR c hC
    exact mbqcVerifierCopies_modes sourceRounds plans hPlan q hq r hR c (by omega)
  · intro q hq
    exact ((mbqcVerifierCopies_bounded sourceRounds plans q hq).2).trans hFirst

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCFrontAccept


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

theorem conjunctionWord_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have hFold (s : Str) (first : Bool) : s.foldl (fun a b => a && b) first = (first && s.all id) := by
    induction s generalizing first with
    | nil => simp
    | cons b rest ih => simp [ih,Bool.and_assoc]
  have h : (fun w : Str => [w.foldl (fun a b => a && b) true]) = fun w => [w.all id] := by
    funext w
    simp [hFold]
  exact h ▸ FiniteStateReadout.polytime (fun (a b : Bool) => a && b) (fun b => [b]) true

/-- The literal front acceptance is the source verdict and every trap
flag in the original clipped transcript. Source acceptance guarantees
that the private key replay has a complete retained bank. -/
theorem rspMBQCFrontAccept_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan),
        let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let terminalFirst := sourceRounds+mbqcPlanEdgeRounds plans
        let past := tr.take sourceRounds
        let raw := past.map fun row => row.2.take (V.msgBound x)
        let accepted := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m keyTape
        let checks := copies.map fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns
        setup (V.view x tape past) = p.encode → p.Valid →
        p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        (∀ q ∈ plans, q.Valid) → terminalFirst ≤ tr.length →
        f (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape (V.view x tape tr) plans) = [accepted && checks.all id] := by
  obtain ⟨source,hSource,hs⟩ := rspPrivateStageAccepted_polytime hS hSetup
  obtain ⟨trap,hTrap,ht⟩ := rspPreparedTrapFlags_polytime hS hSetup
  choose field hField hF using (fun i : Fin 7 => tupField_polytime i)
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => [w.getD 0 false])
  let sourceInput (w : Str) := tup [field 0 w,field 5 w]
  have hSourceInput : PolyTimeComputable sourceInput := (hField 0).tup2 (hField 5)
  let check (w : Str) := [(bit (source (sourceInput w)) ++ trap w).all id]
  have hCheck : PolyTimeComputable check := conjunctionWord_polytime.comp ((hBit.comp (hSource.comp hSourceInput)).append hTrap)
  refine ⟨check,hCheck,?_⟩
  intro V x tape keyTape maskTape tr p hSide plans sourceRounds m copies terminalFirst past raw accepted log keys checks hSetupEq hValid hSetupModes hPlan hFirst
  let view := V.view x tape tr
  let a : Fin 7 → Str := ![unary sourceRounds,unary terminalFirst,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hS : source (sourceInput w) = unary accepted.toNat := by
    dsimp only [sourceInput]
    rw [hA 0,hA 5]
    exact hs V p x tape tr sourceRounds hSetupEq hValid
  have hBitEq : bit (source (sourceInput w)) = [accepted] := by
    rw [hS,hb _ (by cases accepted <;> decide)]
    cases accepted <;> rfl
  change [(bit (source (sourceInput w)) ++ trap w).all id] = _
  rw [hBitEq]
  cases hAccept : accepted
  · rfl
  · have hKept : p.modes.length ≤ log.retained.length := by
      exact (rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw hAccept).ge
    have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
      rw [mbqcSourceModes_width]
      simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
    have hM : m ≤ p.modes.length := by
      rw [hSetupModes,rspPaddedModes_length,hArea]
      exact (le_max_right p.defect m).trans (rspGridSide_least _).1
    have hFlags : trap w = checks := ht V x tape keyTape maskTape tr sourceRounds p plans hSetupEq hValid hM hKept hPlan hFirst
    rw [hFlags]
    rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCViewProgram


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate7_rspConfigurationFromView_polytime {config : Str → Str} (hConfig : PolyTimeComputable config) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)),
      f (V.view x tape tr) = config (tup [x,tape]) := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  refine ⟨fun w => config (tup [field 0 w,field 1 w]),hConfig.comp ((hField 0).tup2 (hField 1)),?_⟩
  intro V x tape tr
  let row := tup (tr.flatMap fun pair => [pair.1.take (V.msgBound x),pair.2.take (V.msgBound x)])
  change config (tup [field 0 (V.view x tape tr),field 1 (V.view x tape tr)]) = _
  rw [show field 0 (V.view x tape tr) = x from hF 0 ![x,tape,row],
    show field 1 (V.view x tape tr) = tape from hF 1 ![x,tape,row]]

/-- Access the internally normalized settings in every phase. Computing
them from the common input and tape gives exactly the same settings on
each clipped transcript prefix. -/
theorem rspPrivateSetupView_polytime {config : Str → Str} (hConfig : PolyTimeComputable config) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] → f (V.view x tape tr) = p.encode := by
  obtain ⟨record,hRecord,hr⟩ := cvqcPrivate7_rspConfigurationFromView_polytime hConfig
  obtain ⟨setup,hSetup,hs⟩ := tupField_polytime (0 : Fin 2)
  refine ⟨setup ∘ record,hSetup.comp hRecord,?_⟩
  intro V x tape tr p plans h
  change setup (record (V.view x tape tr)) = _
  rw [hr V x tape tr,h]
  exact hs ![p.encode,tup (plans.map MBQCCopyPlan.encode)]

/-- Construct the input to the staged verifier on its original clipped
view. Only the public copy dimensions are computed from common input
alone. The private configuration and pads are read from the tape. -/
theorem rspMBQCViewInput_polytime {S : QFHEScheme} (hS : S.Efficient)
    {config geometry : Str → Str} (hConfig : PolyTimeComputable config) (hGeometry : PolyTimeComputable geometry) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
        geometry x = tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code) →
        let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
        let sourceBits := rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        f (V.view x tape tr) = rspPreparedMBQCInput sourceRounds (sourceRounds+mbqcPlanEdgeRounds plans) m
          (mbqcKeyTape tape sourceBits m) (mbqcMaskTape tape sourceBits m) (V.view x tape tr) plans := by
  obtain ⟨record,hRecord,hr⟩ := cvqcPrivate7_rspConfigurationFromView_polytime hConfig
  obtain ⟨bounds,hBounds,hb⟩ := rspPrivatePlanSourceLengths_polytime hS
  obtain ⟨input,hInput,hi⟩ := rspMBQCFrontInput_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let param (j : Fin 2) := field j ∘ record
  have hParam (j : Fin 2) : PolyTimeComputable (param j) := (hField j).comp hRecord
  let length (j : Fin 2) := field j ∘ bounds ∘ param 0
  have hLength (j : Fin 2) : PolyTimeComputable (length j) := (hField j).comp (hBounds.comp (hParam 0))
  let shapes := geometry ∘ common
  have hShapes : PolyTimeComputable shapes := hGeometry.comp hCommon
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let packet (w : Str) := tup [length 0 w,length 1 w,shapes w,param 1 w,identity w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [length 0,length 1,shapes,param 1,identity]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hLength 0
    · exact hLength 1
    · exact hShapes
    · exact hParam 1
    · exact hIdentity
  refine ⟨input ∘ packet,hInput.comp hPacket,?_⟩
  intro V x tape tr p plans hConfigEq hGeometryEq sourceRounds sourceBits m
  let view := V.view x tape tr
  let planBank := tup (plans.map MBQCCopyPlan.encode)
  have hP (j : Fin 2) : param j view = (![p.encode,planBank] : Fin 2 → Str) j := by
    change field j (record view) = _
    rw [hr V x tape tr,hConfigEq]
    exact hF j ![p.encode,planBank]
  have hL (j : Fin 2) : length j view = (![unary sourceRounds,unary sourceBits] : Fin 2 → Str) j := by
    change field j (bounds (param 0 view)) = _
    rw [show param 0 view = p.encode from hP 0,hb]
    exact hF j ![unary sourceRounds,unary sourceBits]
  have hGeo : shapes view = tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code) := by
    change geometry (common view) = _
    let record := tup (tr.flatMap fun (pair : Str × Str) => [pair.1.take (V.msgBound x),pair.2.take (V.msgBound x)])
    rw [show common view = x from hc ![x,tape,record]]
    exact hGeometryEq
  have hId : identity view = view := by simp [identity,StringTransducers.rewriteBits]
  change input (packet view) = _
  dsimp only [packet]
  rw [hL 0,hL 1,hGeo,hP 1,hId]
  exact hi V x tape tr sourceRounds sourceBits plans

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAcceptedTerminalBank


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord HNTest

theorem mbqcVerifierCopies_terminalRounds (v m start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies v m start plans).map MBQCVerifierCopy.terminalRounds =
      (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.terminalRounds := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < plans.length := by simpa only [List.length_map,mbqcVerifierCopies_length] using hi
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at _ _ _ _ _ h]
    rfl

namespace HNTest

/-- Produce the chronological copy layouts and their terminal Pauli keys
from the accepted preparation transcript. Later reports do not influence
any recorded key. -/
theorem rspAcceptedTerminalBank_polytime {S : QFHEScheme} (hS : S.Efficient)
    {config geometry : Str → Str} (hConfig : PolyTimeComputable config) (hGeometry : PolyTimeComputable geometry) :
    ∃ bank : Str → Str, PolyTimeComputable bank ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) [NeZero p.side]
        (plans : List MBQCCopyPlan),
        let ds := plans.map MBQCCopyPlan.dimensions
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceRounds := 2*N+1
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let past := tr.take sourceRounds
        let raw := past.map fun row => row.2.take (V.msgBound x)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m (mbqcKeyTape tape sourceBits m)
        let mask := mbqcMaskTape tape sourceBits m
        let sizes := copies.map MBQCVerifierCopy.terminalRounds
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
        geometry x = tup (ds.map MBQCDimensions.code) →
        p.Valid → p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw = true →
        first+sizes.sum ≤ tr.length →
        bank (V.view x tape tr) = tup [tup (copies.map MBQCVerifierCopy.code),
          tup ((List.range sizes.sum).map (mbqcTerminalKeyAt first copies keys mask V x tr))] := by
  obtain ⟨setup,hSetup,hs⟩ := rspPrivateSetupView_polytime hConfig
  obtain ⟨input,hInput,hi⟩ := rspMBQCViewInput_polytime hS hConfig hGeometry
  obtain ⟨sweep,hSweep,hw⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨terminal,hTerminal,ht⟩ := mbqcTerminalKeyBank_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨counts,hCounts,hn⟩ := mbqcCopyTotals_polytime
  obtain ⟨number,hNumber,he⟩ := tupField_polytime (2 : Fin 4)
  obtain ⟨layout,hLayout,hl⟩ := tupField_polytime (1 : Fin 6)
  let replay := sweep ∘ input
  have hReplay : PolyTimeComputable replay := hSweep.comp hInput
  let size := number ∘ counts ∘ geometry ∘ common
  have hSize : PolyTimeComputable size := hNumber.comp (hCounts.comp (hGeometry.comp hCommon))
  let keys (w : Str) := terminal (tup [replay w,size w])
  have hKeys : PolyTimeComputable keys := hTerminal.comp (hReplay.tup2 hSize)
  refine ⟨fun w => tup [layout (replay w),keys w],(hLayout.comp hReplay).tup2 hKeys,?_⟩
  intro V x tape tr p hSide plans ds N sourceRounds sourceBits m first copies past raw log initial mask sizes
    hConfigEq hGeo hValid hModes hAccept hLength
  let w := V.view x tape tr
  let packet := mbqcSweepInput first copies initial mask w (mbqcPlanModeTable plans)
  have hSetupEq : setup (V.view x tape past) = p.encode := hs V x tape past p plans hConfigEq
  have hKept : p.modes.length ≤ log.retained.length :=
    (rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw hAccept).ge
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hM : m ≤ p.modes.length := by
    rw [hModes,rspPaddedModes_length,hArea]
    exact (le_max_right p.defect m).trans (rspGridSide_least _).1
  have hReplayEq : replay w = packet := by
    change sweep (input (V.view x tape tr)) = _
    rw [hi V x tape tr p plans hConfigEq hGeo]
    exact hw V x tape (mbqcKeyTape tape sourceBits m) mask tr sourceRounds first m p plans hSetupEq hValid hM hKept
  have hTotal : sizes = ds.map MBQCDimensions.terminalRounds := mbqcVerifierCopies_terminalRounds 0 0 sourceRounds plans
  have hSizeEq : size w = unary sizes.sum := by
    change number (counts (geometry (common w))) = _
    let messages := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
    rw [show common w = x from hc ![x,tape,messages],hGeo,hn,hTotal]
    exact he ![unary ((ds.map MBQCDimensions.vertices).sum),unary ((ds.map MBQCDimensions.edgeRounds).sum),
      unary ((ds.map MBQCDimensions.terminalRounds).sum),unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hLayoutEq : layout (replay w) = tup (copies.map MBQCVerifierCopy.code) := by
    rw [hReplayEq]
    exact hl ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (initial.map word),mask,w,tup (mbqcPlanModeTable plans)]
  have hCopies : ∀ q ∈ copies, q.layout.firstRound+q.rounds ≤ first ∧
      q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ initial.length := by
    intro q hq
    have h := mbqcVerifierCopies_bounded sourceRounds plans q hq
    exact ⟨h.2,by simpa only [initial,rspMBQCKeyList,List.length_map,List.length_range] using h.1⟩
  change tup [layout (replay w),terminal (tup [replay w,size w])] = _
  rw [hLayoutEq,hReplayEq,hSizeEq,ht first copies initial mask V x tape tr (mbqcPlanModeTable plans) hCopies hLength]

end HNTest

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCompactMBQCPlacement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate9_flatten_embed {a b : ℕ} (e : Fin a ↪ Fin b) (c : Layered a) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons layer c ih =>
    change (layer.map (Steane.embedInstr e)) ++ (Steane.embedCircuit e c).flatten =
      (layer ++ c.flatten).map (Steane.embedInstr e)
    rw [ih, List.map_append]

private theorem cvqcPrivate9_flatten_singletons {a : ℕ} (c : Layered a) : (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

private theorem cvqcPrivate9_embedInstr_trans {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (g : Instr a) :
    Steane.embedInstr f (Steane.embedInstr e g) = Steane.embedInstr (e.trans f) g := by
  cases g <;> rfl

/-- Placing a singleton-layer schedule twice is the single composed
placement, including its input and report wires. -/
theorem remapStep_trans {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (step : RoundStep a) :
    remapStep f (remapStep e step) = remapStep (e.trans f) step := by
  have hCirc : singletonLayers (Steane.embedCircuit f (singletonLayers (Steane.embedCircuit e step.circ))) =
      singletonLayers (Steane.embedCircuit (e.trans f) step.circ) := by
    change ((Steane.embedCircuit f (singletonLayers (Steane.embedCircuit e step.circ))).flatten.map fun g => [g]) =
      ((Steane.embedCircuit (e.trans f) step.circ).flatten.map fun g => [g])
    apply congrArg (fun word : List (Instr c) => word.map fun g => [g])
    rw [cvqcPrivate9_flatten_embed, cvqcPrivate9_flatten_singletons, cvqcPrivate9_flatten_embed, cvqcPrivate9_flatten_embed, List.map_map]
    apply List.map_congr_left
    intro g _
    exact cvqcPrivate9_embedInstr_trans e f g
  rcases step with ⟨inputs, c, outputs⟩
  simp only [remapStep, List.map_map]
  simpa only [Function.Embedding.coe_trans] using congrArg
    (fun circ => (⟨inputs.map (e.trans f), circ, outputs.map (e.trans f)⟩ : RoundStep _)) hCirc

theorem mbqcSplitPlacement_val {n : ℕ} (area data work : ℕ)
    (hData : data + area ≤ work) (hWork : work + area * 7 ≤ n) (i : Fin (area + area * 7)) :
    (mbqcSplitPlacement area data work hData hWork i).val =
      if i.val < area then data + i.val else work + (i.val - area) := rfl

private theorem cvqcPrivate9_splitPlacement_trans {n total : ℕ} (base work : ℕ)
    (hd : base + total ≤ work) (hw : work + total * 7 ≤ n)
    (area data scratch : ℕ) (hData : data + area ≤ total) (hScratch : scratch + area * 7 ≤ total * 7) :
    let full := mbqcSplitPlacement total base work hd hw
    let part := mbqcSplitPlacement (n := total + total * 7) area data (total + scratch) (by omega) (by omega)
    let placed := mbqcSplitPlacement (n := n) area (base + data) (work + scratch) (by omega) (by omega)
    part.trans full = placed := by
  dsimp only
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  simp only [Function.Embedding.trans_apply, mbqcSplitPlacement_val]
  by_cases hi : i.val < area
  · simp only [hi, if_true]
    rw [if_pos (by omega), Nat.add_assoc]
  · simp only [hi, if_false]
    rw [if_neg (by omega), show total + scratch + (i.val - area) - total = scratch + (i.val - area) by omega,
      Nat.add_assoc]

private theorem cvqcPrivate9_placedMBQCSteps_congr {n data data' work work' : ℕ} (copies : List MBQCDimensions)
    (hData : data + mbqcVertexCount copies ≤ work) (hWork : work + mbqcVertexCount copies * 7 ≤ n)
    (hData' : data' + mbqcVertexCount copies ≤ work') (hWork' : work' + mbqcVertexCount copies * 7 ≤ n)
    (hd : data = data') (hw : work = work') :
    placedMBQCSteps data work copies hData hWork = placedMBQCSteps data' work' copies hData' hWork' := by
  subst data'
  subst work'
  rfl

/-- Local placement into one shared compact data-and-scratch layout
followed by the common physical embedding gives the literal schedules
used by the honest prover. -/
theorem placedMBQCSteps_compact_remap {n total : ℕ} (base work : ℕ)
    (hd : base + total ≤ work) (hw : work + total * 7 ≤ n)
    (data scratch : ℕ) (copies : List MBQCDimensions)
    (hData : data + mbqcVertexCount copies ≤ total)
    (hScratch : scratch + mbqcVertexCount copies * 7 ≤ total * 7) :
    let E := mbqcSplitPlacement total base work hd hw
    let compact := placedMBQCSteps (n := total + total * 7) data (total + scratch) copies (by omega) (by omega)
    let placed := placedMBQCSteps (n := n) (base + data) (work + scratch) copies (by omega) (by omega)
    placed = (compact.1.map (remapStep E), compact.2.map (remapStep E)) := by
  induction copies generalizing data scratch with
  | nil => rfl
  | cons d copies ih =>
    let v := d.vertices
    let grid := MBQCQuantumGrid.affine d.1 d.2
    let E := mbqcSplitPlacement total base work hd hw
    let fresh := mbqcVertexCount copies
    have hD : data + v ≤ total := by simp only [mbqcVertexCount_cons] at hData; omega
    have hS : scratch + v * 7 ≤ total * 7 := by simp only [mbqcVertexCount_cons, Nat.add_mul] at hScratch; omega
    have hD' : (data + v) + fresh ≤ total := by simpa only [mbqcVertexCount_cons, Nat.add_assoc] using hData
    have hS' : (scratch + v * 7) + fresh * 7 ≤ total * 7 := by
      simpa only [mbqcVertexCount_cons, Nat.add_mul, Nat.add_assoc] using hScratch
    let part := mbqcSplitPlacement (n := total + total * 7) v data (total + scratch) (by omega) (by omega)
    let image := mbqcSplitPlacement (n := n) v (base + data) (work + scratch) (by omega) (by omega)
    let localTail := placedMBQCSteps (n := total + total * 7) (data + v) (total + (scratch + v * 7)) copies
      (by omega) (by omega)
    let imageTail := placedMBQCSteps (n := n) (base + (data + v)) (work + (scratch + v * 7)) copies
      (by omega) (by omega)
    have hPart : part.trans E = image := cvqcPrivate9_splitPlacement_trans base work hd hw v data scratch hD hS
    have hTail : imageTail = (localTail.1.map (remapStep E), localTail.2.map (remapStep E)) :=
      ih (data + v) (scratch + v * 7) hD' hS'
    have hMap (steps : List (RoundStep (v + v*7))) :
        (steps.map (remapStep part)).map (remapStep E) = steps.map (remapStep image) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s _
      exact (remapStep_trans part E s).trans (congrArg (fun e => remapStep e s) hPart)
    dsimp only [placedMBQCSteps]
    have hCompact :
        placedMBQCSteps (n := total + total * 7) (data + v) (total + scratch + v * 7) copies
          (by omega) (by omega) = localTail := by
      exact cvqcPrivate9_placedMBQCSteps_congr copies _ _ _ _ rfl (Nat.add_assoc ..)
    have hPlaced :
        placedMBQCSteps (n := n) (base + data + v) (work + scratch + v * 7) copies
          (by omega) (by omega) = imageTail := by
      exact cvqcPrivate9_placedMBQCSteps_congr copies _ _ _ _ (Nat.add_assoc ..) (Nat.add_assoc ..)
    change (grid.schedule.map (remapStep image) ++
        (placedMBQCSteps (n := n) (base + data + v) (work + scratch + v * 7) copies (by omega) (by omega)).1,
      grid.downgradeSchedule.map (remapStep image) ++
        (placedMBQCSteps (n := n) (base + data + v) (work + scratch + v * 7) copies (by omega) (by omega)).2) =
      ((grid.schedule.map (remapStep part) ++
        (placedMBQCSteps (n := total + total * 7) (data + v) (total + scratch + v * 7) copies (by omega) (by omega)).1).map
          (remapStep E),
       (grid.downgradeSchedule.map (remapStep part) ++
        (placedMBQCSteps (n := total + total * 7) (data + v) (total + scratch + v * 7) copies (by omega) (by omega)).2).map
          (remapStep E))
    rw [hCompact, hPlaced, hTail]
    simp only [List.map_append]
    exact Prod.ext (congrArg (· ++ _) (hMap grid.schedule).symm)
      (congrArg (· ++ _) (hMap grid.downgradeSchedule).symm)

/-- Run all copies in a single compact layout with the active
computation vertices first and their unused scratch immediately after. -/
abbrev compactMBQCProver (copies : List MBQCDimensions) : Prover :=
  let total := mbqcVertexCount copies
  let n := total + total * 7
  let p := placedMBQCSteps (n := n) 0 total copies (by simp [total]) (Nat.le_refl n)
  ⟨n, p.1 ++ p.2⟩

/-- The whole placed continuation is a single embedding of the compact
schedule, even though its rounds were serialized as separate copy sweeps. -/
theorem placedMBQCSteps_full_remap {n : ℕ} (base work : ℕ) (copies : List MBQCDimensions)
    (hd : base + mbqcVertexCount copies ≤ work) (hw : work + mbqcVertexCount copies * 7 ≤ n) :
    let E := mbqcSplitPlacement (mbqcVertexCount copies) base work hd hw
    let placed := placedMBQCSteps (n := n) base work copies hd hw
    placed.1 ++ placed.2 = (compactMBQCProver copies).steps.map (remapStep E) := by
  let total := mbqcVertexCount copies
  let E := mbqcSplitPlacement total base work hd hw
  let placed := placedMBQCSteps (n := n) base work copies hd hw
  let small := placedMBQCSteps (n := total + total * 7) 0 total copies (by simp [total]) (Nat.le_refl _)
  have he : placed = (small.1.map (remapStep E), small.2.map (remapStep E)) := by
    have h := placedMBQCSteps_compact_remap base work hd hw 0 0 copies (by simp) (by simp)
    simpa only [Nat.add_zero] using h
  change placed.1 ++ placed.2 = (small.1 ++ small.2).map (remapStep E)
  rw [he]
  exact (List.map_append ..).symm


end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCStageDispatch


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Dispatch the literal source, edge, and terminal messages against the
same transcript length. Only the two public downgrade bits are sent. -/
theorem rspMBQCStageDispatch_polytime {source edge terminal : Str → Str}
    (hSource : PolyTimeComputable source) (hEdge : PolyTimeComputable edge) (hTerminal : PolyTimeComputable terminal) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds terminalFirst m : ℕ) (plans : List MBQCCopyPlan),
        let view := V.view x tape tr
        let args := rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans
        f args = if tr.length < sourceRounds then source view else
          if tr.length < terminalFirst then edge (rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans)
          else (terminal args).take 2 := by
  obtain ⟨clock,hClock,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  obtain ⟨take,hTake,ht⟩ := takePrefix_polytime
  obtain ⟨phase,hPhase,hp⟩ := ifLt (argument (0 : Fin 3)) (argument 1) (constant 0)
    (ifLt (argument 0) (argument 2) (constant 1) (constant 2))
  choose field hField hF using (fun i : Fin 7 => tupField_polytime i)
  let selectInput (w : Str) := tup [clock (field 5 w),field 0 w,field 1 w]
  have hSelectInput : PolyTimeComputable selectInput := by
    apply tuple_polytime [clock ∘ field 5,field 0,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hClock.comp (hField 5)
    · exact hField 0
    · exact hField 1
  let edgeInput (w : Str) := tup [field 0 w,field 0 w,field 2 w,field 3 w,field 4 w,field 5 w,field 6 w]
  have hEdgeInput : PolyTimeComputable edgeInput := by
    apply tuple_polytime [field 0,field 0,field 2,field 3,field 4,field 5,field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply hField
  let two := StringTransducers.rewriteBits (unary 2) [] (fun _ => [])
  have hTwo : PolyTimeComputable two := StringTransducers.rewriteBits_polytime ..
  let last (w : Str) := take (tup [two w,terminal w])
  have hLast : PolyTimeComputable last := hTake.comp (hTwo.tup2 hTerminal)
  let choices (w : Str) := tup [source (field 5 w),edge (edgeInput w),last w]
  have hChoices : PolyTimeComputable choices := by
    apply tuple_polytime [source ∘ field 5,edge ∘ edgeInput,last]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSource.comp (hField 5)
    · exact hEdge.comp hEdgeInput
    · exact hLast
  refine ⟨fun w => select (tup [phase (selectInput w),choices w]),
    hSelect.comp ((hPhase.comp hSelectInput).tup2 hChoices),?_⟩
  intro V x tape keyTape maskTape tr sourceRounds terminalFirst m plans view args
  let a : Fin 7 → Str := ![unary sourceRounds,unary terminalFirst,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode)]
  have hA (j : Fin 7) : field j args = a j := hF j a
  have hIndex : phase (selectInput args) = unary (if tr.length < sourceRounds then 0 else if tr.length < terminalFirst then 1 else 2) := by
    dsimp only [selectInput]
    rw [show field 5 args = view from hA 5,hc V x tape tr,hA 0,hA 1]
    exact hp ![tr.length,sourceRounds,terminalFirst]
  have hEdge' : edgeInput args = rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans := by
    dsimp only [edgeInput]
    rw [hA 0,hA 2,hA 3,hA 4,hA 5,hA 6]
    rfl
  have hLast' : last args = (terminal args).take 2 := by
    change take (tup [two args,terminal args]) = _
    rw [show two args = unary 2 by simp [two,StringTransducers.rewriteBits],ht]
  change select (tup [phase (selectInput args),choices args]) = _
  dsimp only [choices]
  rw [hIndex,show field 5 args = view from hA 5,hEdge',hLast']
  split
  · exact hs _ 0 (by change 0 < 3; decide)
  · split
    · exact hs _ 1 (by change 1 < 3; decide)
    · exact hs _ 2 (by change 2 < 3; decide)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedMBQCSweep


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Once the source has the required retained prefix, run a literal MBQC
message on the same clipped verifier view and from the same private plan.
The retained descriptions are recovered from the actual encrypted replies. -/
theorem rspPreparedSweepNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let sizes := copies.map MBQCVerifierCopy.rounds
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        ∀ (i : Fin copies.length) (e : BrickworkEdge),
          setup (V.view x tape past) = p.encode → p.Valid → p.modes.length ≤ log.retained.length →
          p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
          (∀ q ∈ plans, q.Valid) → sourceRounds ≤ tr.length →
          (mbqcCopyAtRound sizes (tr.length-sourceRounds)).1 = i.val →
          (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[(mbqcCopyAtRound sizes (tr.length-sourceRounds)).2]? = some e →
          f (rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape (V.view x tape tr) plans) =
            (copies[i].layout.replay copies[i].choice keys maskTape V x tr).edgeMessage e := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨run,hRun,hr⟩ := mbqcSweepNext_polytime
  refine ⟨run ∘ prepare,hRun.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m cs sizes past log ks i e hSetupEq hValid hKept hSetupModes hPlan hFirst hIndex hAt
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hm : m ≤ p.modes.length := by
    rw [hSetupModes,rspPaddedModes_length,hArea]
    exact (le_max_right p.defect m).trans (rspGridSide_least _).1
  let q := cs[i]
  have hq : q ∈ cs := List.getElem_mem i.isLt
  have hLen : q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ ks.length := by
    have hK : ks.length = m := by simp [ks,rspMBQCKeyList]
    rw [hK]
    exact (mbqcVerifierCopies_bounded sourceRounds plans q hq).1
  have hModesEq (r : ℕ) (hR : r < q.layout.rows) (c : ℕ) (hC : c+1 < q.layout.columns) :
      ∃ h : MBQCCopyLayout.vertexIndex q.layout.rows r c q.layout.firstVertex < (mbqcPlanModeTable plans).length,
        (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex q.layout.rows r c q.layout.firstVertex] =
          List.ofFn (q.choice.mode r c).bits :=
    mbqcVerifierCopies_modes sourceRounds plans hPlan q hq r hR c (by omega)
  have hDuration : (sizes.take i.val).sum = mbqcPlanEdgeRounds (plans.take i.val) := by
    dsimp only [sizes,cs,mbqcPlanEdgeRounds]
    rw [mbqcVerifierCopies_orderedRounds]
    simp only [List.map_take]
  have hStart : q.layout.firstRound = sourceRounds + (sizes.take i.val).sum := by
    dsimp only [q,cs]
    rw [mbqcVerifierCopies_at_zero,hDuration]
  change run (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds sourceRounds m p plans hSetupEq hValid hm hKept]
  exact hr sourceRounds cs ks maskTape V x tape tr (mbqcPlanModeTable plans) i e hFirst hIndex hStart hAt hLen hModesEq

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCFrontNext


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- The chronological message rule for one round of the source and MBQC front. -/
def RSPMBQCFrontNextSpec (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (tr : List (Str × Str)) (sourceRounds : ℕ) (p : RSPPublicSetup)
    (plans : List MBQCCopyPlan) (msg : Str) : Prop :=
  let m := mbqcPlanVertices plans
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let terminalFirst := sourceRounds + mbqcPlanEdgeRounds plans
  let view := V.view x tape tr
  let past := tr.take sourceRounds
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
  let keys := rspMBQCKeyList log m keyTape
  p.Valid →
  (tr.length < sourceRounds → setup view = p.encode →
    msg = rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x))) ∧
  (setup (V.view x tape past) = p.encode → p.modes.length ≤ log.retained.length →
    (p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape))) →
    (∀ q ∈ plans, q.Valid) →
    (sourceRounds ≤ tr.length → tr.length < terminalFirst →
      let sizes := copies.map MBQCVerifierCopy.rounds
      ∃ (i : Fin copies.length) (e : BrickworkEdge),
        (mbqcCopyAtRound sizes (tr.length-sourceRounds)).1 = i.val ∧
        (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[(mbqcCopyAtRound sizes (tr.length-sourceRounds)).2]? = some e ∧
        msg = (copies[i].layout.replay copies[i].choice keys maskTape V x tr).edgeMessage e) ∧
    (terminalFirst ≤ tr.length → tr.length-terminalFirst < (copies.map MBQCVerifierCopy.terminalRounds).sum →
      ∃ (i : Fin copies.length) (row : ℕ),
        mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) (tr.length-terminalFirst) = (i.val,row) ∧
        let q := copies[i]
        let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
        msg = List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))))

/-- The source, brickwork edge sweep, and Pauli downgrade share one
polynomial-time next-message program on the verifier's clipped view. -/
theorem rspMBQCFrontNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let terminalFirst := sourceRounds + mbqcPlanEdgeRounds plans
        let view := V.view x tape tr
        let msg := f (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans)
        RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans msg := by
  obtain ⟨source,hSource,hs⟩ := rspPrivateStageNext_polytime hS hSetup
  obtain ⟨edge,hEdge,he⟩ := rspPreparedSweepNext_polytime hS hSetup
  obtain ⟨terminal,hTerminal,ht⟩ := rspPreparedTerminalRecord_polytime hS hSetup
  obtain ⟨f,hf,hf'⟩ := rspMBQCStageDispatch_polytime hSource hEdge hTerminal
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans
  dsimp only
  unfold RSPMBQCFrontNextSpec
  intro m copies terminalFirst view past log keys hValid
  let msg := f (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans)
  have hDispatch := hf' V x tape keyTape maskTape tr sourceRounds terminalFirst m plans
  have hMsg : msg = if tr.length < sourceRounds then source view else if tr.length < terminalFirst then
    edge (rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape view plans) else
    (terminal (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans)).take 2 := hDispatch
  constructor
  · intro hEarly hSetupEq
    change msg = _
    rw [hMsg,if_pos hEarly]
    exact hs V p x tape tr hSetupEq hValid
  · intro hSetupEq hKept hSetupModes hPlan
    constructor
    · intro hFirst hNext sizes
      have hSizes : sizes.sum = mbqcPlanEdgeRounds plans := by
        dsimp only [sizes,copies,mbqcPlanEdgeRounds]
        rw [mbqcVerifierCopies_orderedRounds]
      have hWithin : tr.length-sourceRounds < sizes.sum := by
        change tr.length < sourceRounds+mbqcPlanEdgeRounds plans at hNext
        omega
      obtain ⟨j,hIndex,hRound⟩ := mbqcCopyAtRound_within hWithin
      let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
      let eIndex := (mbqcCopyAtRound sizes (tr.length-sourceRounds)).2
      let es := brickworkEdges copies[i].layout.rows copies[i].layout.columns
      have hFit : eIndex < es.length := by
        change (mbqcCopyAtRound sizes (tr.length-sourceRounds)).2 < (copies.map MBQCVerifierCopy.rounds)[j.val]'j.isLt at hRound
        rw [List.getElem_map] at hRound
        exact hRound
      let e := es[eIndex]
      have hAt : es[eIndex]? = some e := List.getElem?_eq_getElem hFit
      refine ⟨i,e,hIndex,hAt,?_⟩
      change msg = _
      rw [hMsg,if_neg (Nat.not_lt.mpr hFirst),if_pos hNext]
      exact he V x tape keyTape maskTape tr sourceRounds p plans i e hSetupEq hValid hKept hSetupModes hPlan hFirst hIndex hAt
    · intro hFirst hNext
      have hBefore : sourceRounds ≤ tr.length := by change sourceRounds+mbqcPlanEdgeRounds plans ≤ tr.length at hFirst; omega
      have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
        rw [mbqcSourceModes_width]
        simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
      have hm : m ≤ p.modes.length := by
        rw [hSetupModes,rspPaddedModes_length,hArea]
        exact (le_max_right p.defect m).trans (rspGridSide_least _).1
      obtain ⟨i,row,hAt,hRec⟩ := ht V x tape keyTape maskTape tr sourceRounds p plans hSetupEq hValid hm hKept hFirst hNext
      let q := copies[i]
      let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
      let command := List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))
      have hRecord : terminal (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape view plans) =
          command ++ [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := hRec
      refine ⟨i,row,hAt,?_⟩
      change msg = command
      rw [hMsg,if_neg (Nat.not_lt.mpr hBefore),if_neg (Nat.not_lt.mpr hFirst),hRecord]
      have hLen : command.length = 2 := List.length_ofFn
      rw [List.take_append_of_le_length hLen.ge,List.take_of_length_le hLen.le]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFrontPublicBounds


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The source and MBQC front has a public round count and a public
random-tape prefix length. Private shuffle and selection coins can be
allocated after the source, key, and mask prefix. -/
theorem rspFrontPublicBounds_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str),
        let ds := plans.map MBQCCopyPlan.dimensions
        let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let srcBits := N * rspAttemptCoinWidth S p.security p.depth p.bits
        f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]) =
          tup [unary (2*N+1+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum),
            unary (srcBits+4*mbqcPlanVertices plans+mbqcPlanVertices plans),unary cap] := by
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromPublicGeometry_polytime
  obtain ⟨lengths,hLengths,hl⟩ := rspPrivatePlanSourceLengths_polytime hS
  obtain ⟨totals,hTotals,ht⟩ := mbqcCopyTotals_polytime
  choose field hField hF using (fun i : Fin 8 => tupField_polytime i)
  choose first hFirst hP using (fun i : Fin 2 => tupField_polytime i)
  choose last hLast hL using (fun i : Fin 4 => tupField_polytime i)
  let source (i : Fin 2) := first i ∘ lengths ∘ setup
  have hSource (i : Fin 2) : PolyTimeComputable (source i) := (hFirst i).comp (hLengths.comp hSetup)
  let copies (i : Fin 4) := last i ∘ totals ∘ field 6
  have hCopies (i : Fin 4) : PolyTimeComputable (copies i) := (hLast i).comp (hTotals.comp (hField 6))
  let totalRounds (w : Str) := source 0 w ++ copies 1 w ++ copies 2 w
  have hRounds : PolyTimeComputable totalRounds := ((hSource 0).append (hCopies 1)).append (hCopies 2)
  let four := StringTransducers.rewriteBits [] [] (fun _ => unary 4)
  have hFour : PolyTimeComputable four := StringTransducers.rewriteBits_polytime ..
  let totalCoins (w : Str) := source 1 w ++ four (copies 0 w) ++ copies 0 w
  have hCoins : PolyTimeComputable totalCoins :=
    ((hSource 1).append (hFour.comp (hCopies 0))).append (hCopies 0)
  let f (w : Str) := tup [totalRounds w,totalCoins w,field 5 w]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [totalRounds,totalCoins,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hRounds
    · exact hCoins
    · exact hField 5
  refine ⟨f,hf,?_⟩
  intro C₀ d κ depth bits cap plans code ds p N srcBits
  let publicSetup := rspSetupFromPublicGeometry C₀ d κ depth bits cap ds code
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hSet : setup w = publicSetup.encode := hs C₀ d κ depth bits cap ds code
  have hEqualLength : publicSetup.modes.length = p.modes.length := by
    have h := (rspSetupFromPublicGeometry_sameSizes C₀ d κ depth bits cap plans code).2
    exact congrFun h 1
  have hLen : lengths (setup w) = tup [unary (2*N+1),unary srcBits] := by
    rw [hSet,hl publicSetup,hEqualLength]
    rfl
  have hSrc (j : Fin 2) : source j w = (![unary (2*N+1),unary srcBits] : Fin 2 → Str) j := by
    change first j (lengths (setup w)) = _
    rw [hLen]
    exact hP j ![unary (2*N+1),unary srcBits]
  let counts : Fin 4 → Str := ![unary (mbqcPlanVertices plans),unary (mbqcPlanEdgeRounds plans),
    unary ((ds.map MBQCDimensions.terminalRounds).sum),unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hCounts (j : Fin 4) : copies j w = counts j := by
    change last j (totals (field 6 w)) = _
    rw [show field 6 w = tup (ds.map MBQCDimensions.code) from hA 6,ht ds]
    exact hL j counts
  have hFourEq (m : ℕ) : four (unary m) = unary (4*m) := by
    simp only [four,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show List.replicate (m+1) true = true :: List.replicate m true from List.replicate_succ,
        List.flatMap_cons,ih]
      change List.replicate 4 true ++ List.replicate (4*m) true = _
      rw [← List.replicate_add,Nat.mul_succ,Nat.add_comm]
  have hJoin (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
  change f w = _
  dsimp only [f,totalRounds,totalCoins]
  rw [show source 0 w = unary (2*N+1) from hSrc 0,show source 1 w = unary srcBits from hSrc 1,
    show copies 0 w = unary (mbqcPlanVertices plans) from hCounts 0,show copies 1 w = unary (mbqcPlanEdgeRounds plans) from hCounts 1,
    show copies 2 w = unary ((ds.map MBQCDimensions.terminalRounds).sum) from hCounts 2,hFourEq,show field 5 w = unary cap from hA 5]
  simp only [hJoin]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFrontClassicalVerifier


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Build a concrete PPT verifier for the original source and MBQC front.
Its common input supplies public resources, and only its private tape can
influence the normalized preparation settings. The verdict is an acknowledgment
of source and trap acceptance, for use before authenticated evaluation. -/
theorem uniformSourceMBQCVerifier {S : QFHEScheme} (hS : S.Efficient)
    {parameters config extraCoins : Str → Str} (hParameters : PolyTimeComputable parameters)
    (hConfig : PolyTimeComputable config) (hExtra : PolyTimeComputable extraCoins) :
    ∃ (V : ClassicalVerifier) (setup : Str → Str), V.IsPPT ∧ PolyTimeComputable setup ∧
      ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code x tape : Str),
        let ds := plans.map MBQCCopyPlan.dimensions
        let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceRounds := 2*N+1
        let sourceBits := N * rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        let keyTape := mbqcKeyTape tape sourceBits m
        let maskTape := mbqcMaskTape tape sourceBits m
        ∀ [NeZero p.side],
          parameters x = tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code] →
          config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
          1 ≤ C₀ → 0 < d → (∀ q ∈ plans, q.Valid) →
          V.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum ∧
          V.coinLen x = sourceBits+4*m+m+(extraCoins x).length ∧ V.msgBound x = cap ∧
          ∀ (tr : List (Str × Str)),
            setup (V.view x tape tr) = p.encode ∧
            RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans (V.next (V.view x tape tr)) ∧
            (sourceRounds+mbqcPlanEdgeRounds plans ≤ tr.length →
              let raw := (tr.take sourceRounds).map fun row => row.2.take cap
              let src := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
                (sourceFirstDecoder p.evalCode) tape raw
              let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
                (sourceFirstDecoder p.evalCode) tape raw
              let keys := rspMBQCKeyList log m keyTape
              let checks := (mbqcVerifierCopies 0 0 sourceRounds plans).map
                (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns)
              V.output (V.view x tape tr) = if src && checks.all id then some [] else none) := by
  obtain ⟨dims,hDims,hd⟩ := tupField_polytime (6 : Fin 8)
  obtain ⟨setup,hSetup,hs⟩ := rspPrivateSetupView_polytime hConfig
  obtain ⟨prepare,hPrepare,hp⟩ := rspMBQCViewInput_polytime hS hConfig (hDims.comp hParameters)
  obtain ⟨next,hNext,hn⟩ := rspMBQCFrontNext_polytime hS hSetup
  obtain ⟨accept,hAccept,ha⟩ := rspMBQCFrontAccept_polytime hS hSetup
  obtain ⟨bounds,hBounds,hb⟩ := rspFrontPublicBounds_polytime hS
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let size (i : Fin 3) := field i ∘ bounds ∘ parameters
  have hSize (i : Fin 3) : PolyTimeComputable (size i) := (hField i).comp (hBounds.comp hParameters)
  let coins (w : Str) := size 1 w ++ extraCoins w
  have hCoins : PolyTimeComputable coins := (hSize 1).append hExtra
  let verdict (w : Str) := (accept (prepare w)).getD 0 false
  have hbAll : PolyTimeComputable (fun w : Str => [w.getD 0 false]) := by
    let first (state : Option Bool) (b : Bool) := state.or (some b)
    have hFirst (s : Option Bool) (w : Str) : w.foldl first s = s.or w.head? := by
      induction w generalizing s with
      | nil => cases s <;> rfl
      | cons a rest ih => rw [List.foldl_cons,ih]; cases s <;> rfl
    have h : (fun w : Str => [(w.foldl first none).getD false]) = fun w => [w.getD 0 false] := by
      funext w
      rw [hFirst]
      cases w <;> rfl
    exact h ▸ FiniteStateReadout.polytime first (fun s => [s.getD false]) none
  let V : ClassicalVerifier :=
    { rounds := fun x => (size 0 x).length
      coinLen := fun x => (coins x).length
      msgBound := fun x => (size 2 x).length
      next := next ∘ prepare
      output := fun w => if verdict w then some [] else none }
  refine ⟨V,setup,?_,hSetup,?_⟩
  · have hOut : (fun w => encOpt (V.output w)) = fun w => [verdict w] := by
      funext w
      change encOpt (if verdict w then some [] else none) = _
      cases verdict w <;> rfl
    refine ⟨hNext.comp hPrepare,hOut ▸ (hbAll.comp (hAccept.comp hPrepare)),unaryLength_polytime.comp (hSize 0),
      unaryLength_polytime.comp hCoins,unaryLength_polytime.comp (hSize 2),?_⟩
    obtain ⟨r,hr⟩ := (hSize 0).output_length_polynomial
    obtain ⟨c,hc⟩ := hCoins.output_length_polynomial
    obtain ⟨m,hm⟩ := (hSize 2).output_length_polynomial
    refine ⟨r+c+m,fun w => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add (hr w) (hc w)) (hm w)
  · intro C₀ d κ depth bits cap plans code x tape ds p N sourceRounds sourceBits m keyTape maskTape hSide
      hParametersEq hConfigEq hC hdPos hPlan
    let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
    have hGeo : (dims ∘ parameters) x = tup (ds.map MBQCDimensions.code) := by
      change dims (parameters x) = _
      rw [hParametersEq]
      exact hd a
    let out : Fin 3 → Str := ![unary (sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum),
      unary (sourceBits+4*m+m),unary cap]
    have hSizeEq (i : Fin 3) : size i x = out i := by
      change field i (bounds (parameters x)) = _
      rw [hParametersEq,hb C₀ d κ depth bits cap plans code]
      exact hF i out
    have hRounds' : V.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum := by
      change (size 0 x).length = _
      rw [show size 0 x = unary _ from hSizeEq 0]
      simp [unary]
    have hCoins' : V.coinLen x = sourceBits+4*m+m+(extraCoins x).length := by
      change (size 1 x ++ extraCoins x).length = _
      rw [show size 1 x = unary _ from hSizeEq 1,List.length_append]
      simp [unary]
    have hBound' : V.msgBound x = cap := by
      change (size 2 x).length = _
      rw [show size 2 x = unary cap from hSizeEq 2]
      simp [unary]
    have hValid : p.Valid := rspSetupFromModes_valid C₀ d κ depth bits cap _ code hC hdPos
    refine ⟨hRounds',hCoins',hBound',?_⟩
    intro tr
    have hP (past : List (Str × Str)) : setup (V.view x tape past) = p.encode := hs V x tape past p plans hConfigEq
    refine ⟨hP tr,?_,?_⟩
    · change RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans (next (prepare (V.view x tape tr)))
      rw [hp V x tape tr p plans hConfigEq hGeo]
      exact hn V x tape keyTape maskTape tr sourceRounds p plans
    · intro hEnough raw src log keys checks
      have h := ha V x tape keyTape maskTape tr p plans (hP _) hValid rfl hPlan hEnough
      change (if (accept (prepare (V.view x tape tr))).getD 0 false then some [] else none) = _
      rw [hp V x tape tr p plans hConfigEq hGeo,h]
      rw [hBound']
      rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPLoggedPreparedMBQCInput


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- Private preparation input after source reporting. The grouped labels
are supplied directly, so subsequent commands need no source secret key. -/
def rspLoggedPreparedMBQCInput (sourceRounds first m : ℕ) (keyTape maskTape view : Str)
    (plans : List MBQCCopyPlan) (log : RSPAttemptLog) : Str :=
  tup [unary sourceRounds,unary first,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode),
    tup ((log.retained.reverse.map rspComputationLabel).map RSPComputationLabel.encode)]

/-- Compile the same MBQC sweep input from the retained label list, with
the original order, addresses, one-time pads, and clipped sweep records. -/
theorem rspLoggedPreparedMBQCInput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds first m : ℕ) (plans : List MBQCCopyPlan) (log : RSPAttemptLog),
        m ≤ log.retained.length →
        f (rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans log) =
          mbqcSweepInput first (mbqcVerifierCopies 0 0 sourceRounds plans) (rspMBQCKeyList log m keyTape)
            maskTape (V.view x tape tr) (mbqcPlanModeTable plans) := by
  obtain ⟨keys,hKeys,hk⟩ := rspInitialPadKeysWord_polytime
  obtain ⟨copies,hCopies,hc⟩ := mbqcVerifierCopies_polytime
  obtain ⟨modes,hModes,hm⟩ := mbqcPlanModeTable_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let keyArgs (w : Str) := tup [tup [field 7 w,field 3 w],field 2 w]
  have hKeyArgs : PolyTimeComputable keyArgs := (hField 7).tup2 (hField 3) |>.tup2 (hField 2)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let copyArgs (w : Str) := tup [zero w,zero w,field 0 w,field 6 w]
  have hCopyArgs : PolyTimeComputable copyArgs := by
    apply tuple_polytime [zero,zero,field 0,field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hZero
    · exact hZero
    · exact hField 0
    · exact hField 6
  let f (w : Str) := tup [field 1 w,copies (copyArgs w),keys (keyArgs w),field 4 w,field 5 w,modes (field 6 w)]
  have hf : PolyTimeComputable f := by
    apply tuple_polytime [field 1,copies ∘ copyArgs,keys ∘ keyArgs,field 4,field 5,modes ∘ field 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hCopies.comp hCopyArgs
    · exact hKeys.comp hKeyArgs
    · exact hField 4
    · exact hField 5
    · exact hModes.comp (hField 6)
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds first m plans log hFit
  let view := V.view x tape tr
  let labels := log.retained.reverse.map rspComputationLabel
  let encoded := tup (plans.map MBQCCopyPlan.encode)
  let a : Fin 8 → Str := ![unary sourceRounds,unary first,unary m,keyTape,maskTape,view,encoded,
    tup (labels.map RSPComputationLabel.encode)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hLen : m ≤ labels.length := by simpa only [labels,List.length_map,List.length_reverse]
  have hKeyEq : keys (keyArgs w) = tup ((rspMBQCKeyList log m keyTape).map word) := by
    unfold keyArgs
    rw [hA 7,hA 3,hA 2]
    change keys (tup [tup [tup (labels.map RSPComputationLabel.encode),keyTape],unary m]) = _
    rw [hk labels m keyTape hLen]
    simp only [rspMBQCKeyList,rspInitialPadKeysWord,List.map_map,Function.comp_def]
    rfl
  have hCopyEq : copies (copyArgs w) = tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code) := by
    unfold copyArgs
    rw [hA 0,hA 6,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    exact hc 0 0 sourceRounds plans
  change f w = _
  unfold f mbqcSweepInput
  rw [hA 1,hCopyEq,hKeyEq,hA 4,hA 5,hA 6]
  change tup [unary first,tup ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.code),
    tup ((rspMBQCKeyList log m keyTape).map word),maskTape,view,modes encoded] = _
  rw [hm]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Chronological retained axes and answer labels, independent of the
attempt addresses and the discarded source transcript. -/
def RSPAttemptLog.retainedLabels (log : RSPAttemptLog) : List ((Fin 9 → Axis) × Qubits 9) :=
  log.retained.reverse.map fun row => (row.axes,row.label)

/-- Chronological labels of the original computation qubits. -/
abbrev RSPAttemptLog.computationLabels (log : RSPAttemptLog) : List RSPComputationLabel :=
  log.retained.reverse.map rspComputationLabel

theorem rspComputationLabels_eq_of_retainedLabels (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    left.retained.reverse.map rspComputationLabel = right.retained.reverse.map rspComputationLabel := by
  have he := congrArg (List.map fun row : (Fin 9 → Axis) × Qubits 9 => rspComputationLabel ⟨0,row.1,row.2⟩) h
  simp only [RSPAttemptLog.retainedLabels,List.map_map] at he
  change left.retained.reverse.map rspComputationLabel = right.retained.reverse.map rspComputationLabel at he
  exact he

/-- The logged preparation input is invariant under changing the source
addresses and counters while retaining the same chronological labels. -/
theorem rspLoggedPreparedMBQCInput_eq_of_retainedLabels (sourceRounds first m : ℕ)
    (keyTape maskTape view : Str) (plans : List MBQCCopyPlan) (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape view plans left =
      rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape view plans right := by
  unfold rspLoggedPreparedMBQCInput
  rw [rspComputationLabels_eq_of_retainedLabels left right h]

theorem rspMBQCKeyList_eq_of_retainedLabels (left right : RSPAttemptLog) (m : ℕ) (tape : Str)
    (h : left.retainedLabels = right.retainedLabels) :
    rspMBQCKeyList left m tape = rspMBQCKeyList right m tape := by
  unfold rspMBQCKeyList
  rw [rspComputationLabels_eq_of_retainedLabels left right h]

theorem rspMBQCKeyList_eq_of_computationLabels (left right : RSPAttemptLog) (m : ℕ) (tape : Str)
    (h : left.computationLabels = right.computationLabels) :
    rspMBQCKeyList left m tape = rspMBQCKeyList right m tape := by
  unfold rspMBQCKeyList
  change left.retained.reverse.map rspComputationLabel = right.retained.reverse.map rspComputationLabel at h
  rw [h]

/-- The private Bell parity table depends only on the retained tagged
axes and labels. -/
theorem rspTagPrivateLabel_eq_of_retainedLabels (r : ℕ) (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    rspTagPrivateLabel r left = rspTagPrivateLabel r right := by
  funext p
  let index := p.1.1.val*r+p.1.2.val
  let field (a : (Fin 9 → Axis) × Qubits 9) := (a.1 p.2.succ,a.2 p.2.succ)
  have hAt (log : RSPAttemptLog) :
      rspTagPrivateLabel r log p = (log.retainedLabels[index]?.map field).getD (Z,false) := by
    unfold RSPAttemptLog.retainedLabels rspTagPrivateLabel
    change (match log.retained.reverse[index]? with
      | none => (Z,false)
      | some kept => (kept.axes p.2.succ,kept.label p.2.succ)) = _
    rw [List.getElem?_map]
    cases log.retained.reverse[index]? <;> rfl
  rw [hAt left,hAt right,h]

theorem rspTagPrivateTable_eq_of_retainedLabels (r : ℕ) [NeZero r] (left right : RSPAttemptLog)
    (h : left.retainedLabels = right.retainedLabels) :
    rspTagPrivateTable r (rspTagPrivateLabel r left) = rspTagPrivateTable r (rspTagPrivateLabel r right) :=
  congrArg (rspTagPrivateTable r) (rspTagPrivateLabel_eq_of_retainedLabels r left right h)

theorem rspTagReplyAccepted_eq_of_retainedLabels (r : ℕ) [NeZero r] (left right : RSPAttemptLog) (raw : Str)
    (h : left.retainedLabels = right.retainedLabels) :
    rspTagReplyAccepted r left raw = rspTagReplyAccepted r right raw := by
  unfold rspTagReplyAccepted
  rw [rspTagPrivateLabel_eq_of_retainedLabels r left right h]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSyntheticPreparedLog


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement

/-- The verifier's original tape representation can realize any finite
array of chosen attempt coins while retaining the later private suffix. -/
theorem exists_rspAttemptTape {S : QFHEScheme} {κ L bits N : ℕ}
    (coins : Fin N → RSPAttemptCoins S κ L bits) (later : Str) :
    ∃ tape : Str, tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧
      ∀ i : Fin N, rspAttemptCoinsAt S κ L bits i.val tape = coins i := by
  let setup (i : Fin N) : RSPAttemptSetupCoins bits :=
    Prod.mk (((coins i).keep,(coins i).test),(coins i).tags) (coins i).equatorial
  let cipher (i : Fin N) : RSPAttemptCipherCoins S κ L := ((coins i).keygen,(coins i).encrypt)
  let chart := rspCoinTapeSections S κ L bits N
  let block := chart.symm (setup,cipher)
  let pre := List.ofFn block
  have hSize : pre.length = N*rspAttemptCoinWidth S κ L bits := List.length_ofFn
  refine ⟨pre++later,by rw [← hSize,List.drop_left],?_⟩
  intro i
  rw [rspAttemptCoinsAt_append S κ L bits N i.val pre later hSize i.isLt]
  change rspAttemptCoinsAt S κ L bits i.val (List.ofFn block) = coins i
  rw [← rspCoinTapeSections_parse S κ L bits N block i]
  change rspAttemptCoinsFromSections ((chart block).1 i) ((chart block).2 i) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem sampleRSPTagAxes_surjective (bits : ℕ) : Function.Surjective (sampleRSPTagAxes bits) := by
  intro tags
  let E : (Fin 8 → Axis) ≃ Fin (5^8) := finFunctionFinEquiv
  let t := E tags
  have hWidth : 5^8 ≤ 2^(tagSampleBits bits) := by
    calc
      5^8 ≤ 2^19 := by decide
      _ ≤ 2^(tagSampleBits bits) := Nat.pow_le_pow_right (by decide) (by unfold tagSampleBits; omega)
  let j := Fin.castLE hWidth t
  refine ⟨(bitsEquivFin (tagSampleBits bits)).symm j,?_⟩
  unfold sampleRSPTagAxes
  rw [Equiv.apply_symm_apply]
  change E.symm (residueTicket j) = tags
  rw [show residueTicket j = t from Fin.ext (Nat.mod_eq_of_lt t.isLt),Equiv.symm_apply_apply]

private theorem cvqcPrivate17_completed_rawPairs (rows : List Str) :
    rspCompletedReplies (rows.flatMap (fun w => [w,[]])) = rows.map (fun w => (w,[])) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,rspCompletedReplies,List.map_cons,ih]

private theorem cvqcPrivate17_rawPairs_length (rows : List Str) :
    (rows.flatMap (fun w => [w,[]])).length = 2*rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ih]
    omega

/-- The literal verifier replay of these already packed synthetic rows has
no tests and retains the prescribed labels. -/
theorem rspPreparedPrefix_allKeeps_of_packed {S : QFHEScheme} (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (coins : Fin N → RSPAttemptCoins S κ L bits) (reports : Fin N → Str)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (hK : modes.length ≤ N) (hKeep : ∀ i, rspChoosePreparation C₀ modes.length d (coins i).keep = true)
    (hAxes : ∀ i : Fin modes.length,
      rspPreparationAxes modes[i] (bitsEquivFin 2 (coins (Fin.castLE hK i)).equatorial)
        (sampleRSPTagAxes bits (coins (Fin.castLE hK i)).tags) = axes i)
    (hDecode : ∀ i : Fin modes.length,
      rspAttemptDecode decode (.prepare (axes i)) (coins (Fin.castLE hK i)) (reports (Fin.castLE hK i)) = List.ofFn (labels i))
    (hCoins : ∀ i : Fin N, rspAttemptCoinsAt S κ L bits i.val tape = coins i) :
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((List.ofFn reports).flatMap (fun w => [w,[]]))
      log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) := by
  let raw := (List.ofFn reports).flatMap (fun w => [w,[]])
  have hLen : raw.length = 2*N := by simp only [raw,cvqcPrivate17_rawPairs_length,List.length_ofFn]
  change let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw;
    log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i))
  dsimp only
  rw [rspVerifierPrefixLog_eq_indexed,hLen,show 2*N/2 = N by omega]
  let read (i : ℕ) := rspAttemptCoinsAt S κ L bits i tape
  let reply (i : ℕ) := (rspCompletedReplies raw).getD i ([],[])
  let choose := rspIndexedChoice C₀ modes.length d read
  have hChoose (i : ℕ) (hi : i < N) : choose i = true := by
    change rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits i tape).keep = true
    rw [hCoins ⟨i,hi⟩]
    exact hKeep ⟨i,hi⟩
  have hKept (n : ℕ) (hn : n ≤ N) : rspKeptIndices choose modes.length n = List.range (min modes.length n) := by
    unfold rspKeptIndices
    have hFilter : (List.range n).filter choose = List.range n := List.filter_eq_self.mpr
      (fun i hi => hChoose i ((List.mem_range.mp hi).trans_le hn))
    rw [hFilter,List.take_range]
  have hNext (i : ℕ) (hi : i < N) : rspIndexedRequest C₀ d modes read i =
      .prepare (rspPreparationAxes (modes.getD (min modes.length i) .computational)
        (bitsEquivFin 2 (read i).equatorial) (sampleRSPTagAxes bits (read i).tags)) := by
    have h := hChoose i hi
    change rspChoosePreparation C₀ modes.length d (read i).keep = true at h
    simp only [rspIndexedRequest,rspAttemptRequestAtCount,h,show rspKeptIndices (rspIndexedChoice C₀ modes.length d read) modes.length i = _ from hKept i hi.le,List.length_range,if_true]
  have hBefore (i : Fin modes.length) : rspIndexedRequest C₀ d modes read i.val = .prepare (axes i) := by
    rw [hNext i.val (i.isLt.trans_le hK),Nat.min_eq_right i.isLt.le,List.getD_eq_getElem _ _ i.isLt]
    change RSPAttemptRequest.prepare (rspPreparationAxes modes[i] (bitsEquivFin 2 (rspAttemptCoinsAt S κ L bits i.val tape).equatorial)
      (sampleRSPTagAxes bits (rspAttemptCoinsAt S κ L bits i.val tape).tags)) = .prepare (axes i)
    rw [show rspAttemptCoinsAt S κ L bits i.val tape = coins (Fin.castLE hK i) from hCoins (Fin.castLE hK i),hAxes i]
  have hReply (i : Fin modes.length) : (reply i.val).1 = reports (Fin.castLE hK i) := by
    have hi : i.val < (List.ofFn reports).length := by simpa only [List.length_ofFn] using i.isLt.trans_le hK
    simp only [reply,raw,cvqcPrivate17_completed_rawPairs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,
      dif_pos (i.isLt.trans_le hK),Option.map_some,Option.getD_some]
    rfl
  have hTests : ((List.range N).filter (fun i => !(choose i))).length = 0 := by
    suffices (List.range N).filter (fun i => !(choose i)) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [hChoose i (List.mem_range.mp hi)]
  have hWins : ((List.range N).filter (rspIndexedWin decode C₀ d modes read reply)).length = 0 := by
    suffices (List.range N).filter (rspIndexedWin decode C₀ d modes read reply) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp only [rspIndexedWin,hNext i (List.mem_range.mp hi),Bool.false_eq_true,not_false_eq_true]
  refine ⟨hTests,hWins,?_⟩
  simp only [RSPAttemptLog.retainedLabels,rspIndexedLog,List.reverse_reverse,List.map_map]
  change (rspKeptIndices choose modes.length N).map
    ((fun row : RSPRetainedPreparation => (row.axes,row.label)) ∘ rspIndexedRetained decode C₀ d modes read reply) = _
  rw [hKept N le_rfl,Nat.min_eq_left hK]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    have hi : j < modes.length := by simpa only [List.length_ofFn] using hk
    let i : Fin modes.length := ⟨j,hi⟩
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change ((rspIndexedRetained decode C₀ d modes read reply i.val).axes,
      (rspIndexedRetained decode C₀ d modes read reply i.val).label) = (axes i,labels i)
    unfold rspIndexedRetained
    rw [hBefore i,hReply i]
    change (axes i,fun j => (rspAttemptDecode decode (.prepare (axes i))
      (rspAttemptCoinsAt S κ L bits i.val tape) (reports (Fin.castLE hK i))).getD j.val false) = (axes i,labels i)
    rw [show rspAttemptCoinsAt S κ L bits i.val tape = coins (Fin.castLE hK i) from hCoins (Fin.castLE hK i),hDecode i]
    congr 1
    funext j
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos j.isLt]
    rfl

/-- If every original attempt chooses preparation, the chosen coins and
raw reports realize the prescribed first K axes and labels. Attempts
after K keep their literal clock positions without adding to the log. -/
theorem rspPreparedPrefix_allKeeps {S : QFHEScheme} (κ L bits C₀ d N cap : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (later : Str)
    (coins : Fin N → RSPAttemptCoins S κ L bits) (reports : Fin N → Str)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (hK : modes.length ≤ N) (hKeep : ∀ i, rspChoosePreparation C₀ modes.length d (coins i).keep = true)
    (hCap : ∀ i, (reports i).length ≤ cap)
    (hAxes : ∀ i : Fin modes.length,
      rspPreparationAxes modes[i] (bitsEquivFin 2 (coins (Fin.castLE hK i)).equatorial)
        (sampleRSPTagAxes bits (coins (Fin.castLE hK i)).tags) = axes i)
    (hDecode : ∀ i : Fin modes.length,
      rspAttemptDecode decode (.prepare (axes i)) (coins (Fin.castLE hK i)) (reports (Fin.castLE hK i)) = List.ofFn (labels i)) :
    ∃ tape raw, tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ raw.length = 2*N ∧
      (∀ w ∈ raw, w.length ≤ cap) ∧
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
      log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) := by
  obtain ⟨tape,hTape,hCoins⟩ := exists_rspAttemptTape coins later
  let raw := (List.ofFn reports).flatMap (fun w => [w,[]])
  have hLen : raw.length = 2*N := by simp only [raw,cvqcPrivate17_rawPairs_length,List.length_ofFn]
  have hWidth : ∀ w ∈ raw, w.length ≤ cap := by
    intro w hw
    obtain ⟨row,hRow,hMem⟩ := List.mem_flatMap.mp hw
    rcases List.mem_cons.mp hMem with rfl | hEmpty
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
      exact hCap i
    · obtain rfl := List.mem_singleton.mp hEmpty
      exact Nat.zero_le _
  refine ⟨tape,raw,hTape,hLen,hWidth,?_⟩
  exact rspPreparedPrefix_allKeeps_of_packed κ L bits C₀ d N modes decode tape coins reports
    axes labels hK hKeep hAxes hDecode hCoins

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPreparedSourceHistory


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement

/-- A canonical retained bank can be represented by an actual source
transcript with the same later private tape. All attempts in the
representative choose preparation, so its score check passes with zero
tests and its remaining decision is the original Bell test. -/
theorem rspPreparedSourceHistory_of_correct {S : QFHEScheme} (κ L bits C₀ d r cap : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (later : Str)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε) (hε : ε < (1/512 : ℝ))
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (hAttempts : modes.length ≤ rspAttemptCount C₀ modes.length d)
    (hKeep : ∃ coin : Qubits bits, rspChoosePreparation C₀ modes.length d coin = true)
    (hMode : ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0)
    (hCap : ∀ (W : Fin 9 → Axis) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ cap) :
    let N := rspAttemptCount C₀ modes.length d
    let decode := sourceFirstDecoder sourceCircuit.code
    ∃ tape raw, tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ raw.length = 2*N ∧
      (∀ w ∈ raw, w.length ≤ cap) ∧
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) ∧
      ∀ bell, rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw++[bell]) =
        rspTagReplyAccepted r log bell := by
  intro N decode
  obtain ⟨keep,hKeepTrue⟩ := hKeep
  choose θ hθ using hMode
  choose tags hTags using (fun i : Fin modes.length => sampleRSPTagAxes_surjective bits (fun j => axes i j.succ))
  choose keygen encrypt response hResponse using (fun i : Fin modes.length =>
    sourcePreparedLabel_realized κ L cap σ ε hCorrect hε hDepth hSize (axes i) (labels i) (hCap (axes i)))
  let chosen (i : Fin modes.length) : RSPAttemptCoins S κ L bits :=
    ⟨keep,fun _ => false,tags i,(bitsEquivFin 2).symm (θ i),keygen i,encrypt i⟩
  let fallback : RSPAttemptCoins S κ L bits :=
    ⟨keep,fun _ => false,fun _ => false,fun _ => false,fun _ => false,fun _ => false⟩
  let coins (i : Fin N) := if hi : i.val < modes.length then chosen ⟨i.val,hi⟩ else fallback
  let reports (i : Fin N) := if hi : i.val < modes.length then response ⟨i.val,hi⟩ else []
  have hCoin (i : Fin modes.length) : coins (Fin.castLE hAttempts i) = chosen i := dif_pos i.isLt
  have hReport (i : Fin modes.length) : reports (Fin.castLE hAttempts i) = response i := dif_pos i.isLt
  have hAll : ∀ i, rspChoosePreparation C₀ modes.length d (coins i).keep = true := by
    intro i
    unfold coins
    split <;> exact hKeepTrue
  have hShort : ∀ i, (reports i).length ≤ cap := by
    intro i
    unfold reports
    split
    · rename_i hi
      exact (hResponse ⟨i.val,hi⟩).1
    · exact Nat.zero_le _
  have hAxes (i : Fin modes.length) :
      rspPreparationAxes modes[i] (bitsEquivFin 2 (coins (Fin.castLE hAttempts i)).equatorial)
        (sampleRSPTagAxes bits (coins (Fin.castLE hAttempts i)).tags) = axes i := by
    rw [hCoin i]
    change rspPreparationAxes modes[i] (bitsEquivFin 2 ((bitsEquivFin 2).symm (θ i)))
      (sampleRSPTagAxes bits (tags i)) = axes i
    rw [Equiv.apply_symm_apply,hTags i]
    funext j
    exact Fin.cases (hθ i) (fun _ => rfl) j
  have hDecode (i : Fin modes.length) : rspAttemptDecode decode (.prepare (axes i))
      (coins (Fin.castLE hAttempts i)) (reports (Fin.castLE hAttempts i)) = List.ofFn (labels i) := by
    rw [hCoin i,hReport i]
    exact (hResponse i).2
  obtain ⟨tape,raw,hTape,hLen,hWidth,hTests,hWins,hLabels⟩ :=
    rspPreparedPrefix_allKeeps κ L bits C₀ d N cap modes decode later coins reports axes labels hAttempts
      hAll hShort hAxes hDecode
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  have hRetained : log.retained.length = modes.length := by
    have h := congrArg List.length hLabels
    simpa only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse,List.length_ofFn] using h
  refine ⟨tape,raw,hTape,hLen,hWidth,hLabels,?_⟩
  intro bell
  have hTake : (raw++[bell]).take (2*N) = raw := by
    rw [← hLen,List.take_append_length]
  have hGet : (raw++[bell]).getD (2*N) [] = bell := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hLength' : (raw++[bell]).length = 2*N+1 := by simp only [List.length_append,hLen,List.length_singleton]
  have hChecks : rspAttemptChecks C₀ d modes.length log = true := by
    unfold rspAttemptChecks
    rw [hRetained,show log.tests = 0 from hTests,show log.wins = 0 from hWins]
    simp [rspScoreAccepted,rspScoreDecisionOfCounts]
  change (decide ((raw++[bell]).length = 2*N+1) &&
      rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N))) &&
      rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N)))
        ((raw++[bell]).getD (2*N) [])) = _
  rw [hTake,hGet,hLength',show rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw) = true from hChecks]
  simp only [decide_true,Bool.true_and]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSyntheticAdviceSelection


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic
attribute [local irreducible] RSPPreparedSourceAdvice.index

theorem rspProtectedPreparationWord_length (a : RSPRetainedPreparation) :
    (rspProtectedPreparationWord a).length = 81 := by
  have hList (words : List Str) (h : ∀ w ∈ words, w.length = 4) : (tup words).length = 9*words.length := by
    induction words with
    | nil => rfl
    | cons w ws ih =>
      change (selfDelim w ++ tup ws).length = 9*(ws.length+1)
      rw [List.length_append,selfDelim_length,h w List.mem_cons_self,ih (fun u hu => h u (List.mem_cons_of_mem w hu))]
      omega
  unfold rspProtectedPreparationWord
  rw [hList _ (by intro w hw; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact rspProtectedAxisWord_length ..)]
  rfl

private theorem cvqcPrivate19_protectedWord_labels {left right : RSPRetainedPreparation}
    (h : rspProtectedPreparationWord left = rspProtectedPreparationWord right) :
    (left.axes,left.label) = (right.axes,right.label) := by
  have hSite (i : Fin 9) : (left.axes i,left.label i) = (right.axes i,right.label i) := by
    obtain ⟨f,_,hf⟩ := tupField_polytime i
    have he := congrArg f h
    unfold rspProtectedPreparationWord at he
    rw [hf,hf] at he
    exact (readProtectedAxis_word _ _).symm.trans
      ((congrArg readProtectedAxis he).trans (readProtectedAxis_word _ _))
  exact Prod.ext (funext fun i => congrArg Prod.fst (hSite i)) (funext fun i => congrArg Prod.snd (hSite i))

/-- Obtain the bounded-stack table index from the protected labels, without
inspecting any actual source ciphertext or decryption key. The local
protected row is a fixed 81-cell word independent of all parameters. -/
theorem rspProtectedPreparationIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ a : RSPRetainedPreparation,
      f (rspProtectedPreparationWord a) = unary (RSPPreparedSourceAdvice.index (a.axes,a.label)).val := by
  classical
  let answer (w : Str) : Str :=
    if h : ∃ a, rspProtectedPreparationWord a = w then
      unary (RSPPreparedSourceAdvice.index (h.choose.axes,h.choose.label)).val else []
  obtain ⟨f,hf,hs⟩ := FiniteStateReadout.bounded_polytime 81 answer
  refine ⟨f,hf,fun a => ?_⟩
  have ha : ∃ a', rspProtectedPreparationWord a' = rspProtectedPreparationWord a := ⟨a,rfl⟩
  rw [hs _ (rspProtectedPreparationWord_length a).le,show answer (rspProtectedPreparationWord a) = _ from dif_pos ha]
  exact congrArg (fun p => unary (RSPPreparedSourceAdvice.index p).val) (cvqcPrivate19_protectedWord_labels ha.choose_spec)

/-- A table associates each possible protected bank with a finite row of
independent advice. -/
noncomputable def rspProtectedAdviceRows (payload : (Fin 9 → Axis) → Qubits 9 → Str) : List Str :=
  List.ofFn fun i => let p := RSPPreparedSourceAdvice.index.symm i; payload p.1 p.2

private theorem cvqcPrivate19_lookup_ofFn (lookup : Str → Str)
    (h : ∀ (items : List Str) (i : ℕ) (hi : i < items.length),
      lookup (tup [unary i,tup items]) = items[i])
    {n : ℕ} (f : Fin n → Str) (i : Fin n) :
    lookup (tup [unary i.val,tup (List.ofFn f)]) = f i := by
  rw [h (List.ofFn f) i.val (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

/-- Select arbitrary independent advice using each physically recorded
label row. The header is copied into every successive lookup, while its
contents and their widths can vary with the fixed protocol instance. -/
theorem rspProtectedAdviceRows_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (payload : (Fin 9 → Axis) → Qubits 9 → Str) (rows : List RSPRetainedPreparation),
        f (selfDelim (tup (rspProtectedAdviceRows payload)) ++ tup (rows.map rspProtectedPreparationWord)) =
          tup (rows.map fun a => payload a.axes a.label) := by
  obtain ⟨index,hIndex,hi⟩ := rspProtectedPreparationIndex_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hf using (fun j : Fin 2 => tupField_polytime j)
  let encode (w : Str) := tup [index (field 1 w),field 0 w]
  let getRow := lookup ∘ encode
  have hGetRow : PolyTimeComputable getRow := hLookup.comp ((hIndex.comp (hField 1)).tup2 (hField 0))
  have hFieldAt (a b : Str) : field 0 (tup [a,b]) = a ∧ field 1 (tup [a,b]) = b := by
    exact ⟨hf 0 (![a,b] : Fin 2 → Str),hf 1 (![a,b] : Fin 2 → Str)⟩
  have hEval (payload : (Fin 9 → Axis) → Qubits 9 → Str) (a : RSPRetainedPreparation) :
      getRow (tup [tup (rspProtectedAdviceRows payload),rspProtectedPreparationWord a]) = payload a.axes a.label := by
    let header := tup (rspProtectedAdviceRows payload)
    let row := rspProtectedPreparationWord a
    have hF := hFieldAt header row
    have hArg : encode (tup [header,row]) = tup [unary (RSPPreparedSourceAdvice.index (a.axes,a.label)).val,header] :=
      congrArg₂ (fun z w => tup [z,w]) ((congrArg index hF.2).trans (hi a)) hF.1
    have hValue := cvqcPrivate19_lookup_ofFn lookup hl (fun i => let p := RSPPreparedSourceAdvice.index.symm i; payload p.1 p.2)
      (RSPPreparedSourceAdvice.index (a.axes,a.label))
    exact (congrArg lookup hArg).trans (hValue.trans
      (congrArg (fun p => payload p.1 p.2) (Equiv.symm_apply_apply RSPPreparedSourceAdvice.index (a.axes,a.label))))
  obtain ⟨pair,hPair,hp⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨select,hSelect,hSelectSpec⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hGetRow)
  refine ⟨select ∘ pair,hSelect.comp hPair,fun payload rows => ?_⟩
  change select (pair _) = _
  rw [hp,hSelectSpec]
  simp only [List.map_map,List.flatMap_map,Function.comp_def]
  change rows.flatMap (fun a => selfDelim (getRow (tup [tup (rspProtectedAdviceRows payload),rspProtectedPreparationWord a]))) =
    (rows.map fun a => payload a.axes a.label).flatMap selfDelim
  simp only [List.flatMap_map,hEval]

/-- The fixed table contributes one framed payload for each possible
local label, with no dependence on the number of measured banks. -/
theorem rspProtectedAdviceRows_word_length_le (payload : (Fin 9 → Axis) → Qubits 9 → Str) (cap : ℕ)
    (h : ∀ axes labels, (payload axes labels).length ≤ cap) :
    (tup (rspProtectedAdviceRows payload)).length ≤ (5^9*2^9)*(2*cap+1) := by
  have hRows (ws : List Str) (hw : ∀ w ∈ ws, w.length ≤ cap) : (tup ws).length ≤ ws.length*(2*cap+1) := by
    induction ws with
    | nil => simp [tup]
    | cons w ws ih =>
      have hHead := hw w List.mem_cons_self
      have hTail := ih (fun r hr => hw r (List.mem_cons_of_mem w hr))
      change (selfDelim w++tup ws).length ≤ (ws.length+1)*(2*cap+1)
      rw [List.length_append,selfDelim_length,Nat.add_mul,one_mul]
      omega
  have hBound : ∀ w ∈ rspProtectedAdviceRows payload, w.length ≤ cap := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h _ _
  exact (hRows _ hBound).trans_eq (congrArg (fun n => n*(2*cap+1)) List.length_ofFn)

/-- Protected measurements occupy exactly 163 framed public input cells
per retained bank. -/
theorem rspProtectedPreparationWords_length (rows : List RSPRetainedPreparation) :
    (tup (rows.map rspProtectedPreparationWord)).length = 163*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (selfDelim (rspProtectedPreparationWord row)++tup (rows.map rspProtectedPreparationWord)).length =
      163*(rows.length+1)
    rw [List.length_append,selfDelim_length,rspProtectedPreparationWord_length,ih]
    omega

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSyntheticViewProgram


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic HonestSourceEval

/-- The synthetic view keeps the absolute source clock and the literal
Bell and later reports. The source prefix is generated solely from
the independent preparation coins and replies supplied by the advice. -/
def rspSyntheticView (x later : Str) (rows : List (Str × Str)) (bell tail : Str) : Str :=
  tup [x,rows.flatMap Prod.fst++later,
    rows.flatMap (fun row => tup [[],row.2,[],[]])++tup [[],bell]++tail]

/-- Generate the verifier's entire ordinary view in polynomial time
from prepared source records and the original chronological replies.
This lets the ordinary verifier run on its own independent fabricated
ciphertexts with no decryption key from the tested source call. -/
theorem rspSyntheticView_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (x later : Str) (rows : List (Str × Str)) (bell tail : Str),
        f (tup [x,later,tup (rows.map (fun r => tup [r.1,r.2])),bell,tail]) =
          rspSyntheticView x later rows bell tail := by
  choose top hTop ht using (fun j : Fin 5 => tupField_polytime j)
  choose row hRow hr using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨coins,hCoins,hCoin⟩ := StackMachineComposition.TupleMap.map_polytime (hRow 0)
  let blank := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hBlank : PolyTimeComputable blank := StringTransducers.rewriteBits_polytime ..
  have hBlankValue (w : Str) : blank w = [] := by
    unfold blank StringTransducers.rewriteBits
    induction w with
    | nil => rfl
    | cons b w ih => simpa only [List.flatMap_cons,List.nil_append,List.append_nil] using ih
  let report (w : Str) := tup [blank w,row 1 w,blank w,blank w]
  have hReport : PolyTimeComputable report := by
    apply tuple_polytime [blank,row 1,blank,blank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hBlank | exact hRow 1
  obtain ⟨reports,hReports,hReply⟩ := StackMachineComposition.TupleMap.map_polytime hReport
  let tape (w : Str) := coins (top 2 w)++top 1 w
  have hTape : PolyTimeComputable tape := (hCoins.comp (hTop 2)).append (hTop 1)
  let bellWord (w : Str) := tup [blank w,top 3 w]
  have hBell : PolyTimeComputable bellWord := hBlank.tup2 (hTop 3)
  let history (w : Str) := reports (top 2 w)++bellWord w++top 4 w
  have hHistory : PolyTimeComputable history := ((hReports.comp (hTop 2)).append hBell).append (hTop 4)
  refine ⟨fun w => tup [top 0 w,tape w,history w],tuple_polytime [top 0,tape,history] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTop 0
    · exact hTape
    · exact hHistory
  intro x later frames bell tail
  let a : Fin 5 → Str := ![x,later,tup (frames.map fun r => tup [r.1,r.2]),bell,tail]
  let w := tup (List.ofFn a)
  have hAt (j : Fin 5) : top j w = a j := ht j a
  have hCoinRow (r : Str × Str) : row 0 (tup [r.1,r.2]) = r.1 := hr 0 ![r.1,r.2]
  have hReportRow (r : Str × Str) : report (tup [r.1,r.2]) = tup [[],r.2,[],[]] := by
    unfold report
    rw [show row 1 (tup [r.1,r.2]) = r.2 from hr 1 ![r.1,r.2]]
    simp only [hBlankValue]
  have hTape' : tape w = frames.flatMap Prod.fst++later := by
    unfold tape
    rw [hAt 2,hAt 1]
    change coins (tup (frames.map fun r => tup [r.1,r.2])) ++ later = _
    rw [hCoin]
    simp only [List.flatMap_map,hCoinRow]
  have hHistory' : history w = frames.flatMap (fun r => tup [[],r.2,[],[]])++tup [[],bell]++tail := by
    unfold history bellWord
    rw [hAt 2,hAt 3,hAt 4]
    change reports (tup (frames.map fun r => tup [r.1,r.2])) ++ tup [blank w,bell]++tail = _
    rw [hReply]
    simp only [List.flatMap_map,hReportRow]
    simp only [hBlankValue]
  change tup [top 0 w,tape w,history w] = _
  rw [hAt 0,hTape',hHistory']
  rfl

/-- The packed synthetic view is the verifier's literal framing of that
history. Source outgoing fields are empty, while all later fields remain
the original clipped transcript. -/
theorem rspSyntheticView_eq_view (V : ClassicalVerifier) (x later : Str)
    (rows : List (Str × Str)) (bell : Str) (tail : List (Str × Str))
    (hReports : ∀ r ∈ rows, r.2.length ≤ V.msgBound x) (hBell : bell.length ≤ V.msgBound x) :
    let prior := rows.flatMap (fun r => [([],r.2),([],[])])++[([],bell)]
    let measured := tup (tail.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
    rspSyntheticView x later rows bell measured =
      V.view x (rows.flatMap Prod.fst++later) (prior++tail) := by
  intro prior measured
  unfold rspSyntheticView ClassicalVerifier.view
  simp only [prior,measured,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.take_nil,
    List.take_of_length_le hBell]
  apply congrArg (fun body => tup [x,rows.flatMap Prod.fst++later,body])
  have hSource :
      (rows.flatMap fun r => tup [[],r.2,[],[]]) =
      tup ((rows.flatMap fun r => [(([] : Str),r.2),([],[])]).flatMap fun p =>
        [p.1.take (V.msgBound x),p.2.take (V.msgBound x)]) := by
    rw [List.flatMap_assoc]
    simp only [tup,List.flatMap_assoc]
    apply List.flatMap_congr
    intro row h
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.take_nil,List.take_of_length_le (hReports row h)]
  rw [hSource]
  simp only [tup,List.flatMap_append,List.append_assoc]

/-- The original polynomial-time next command and terminal output can
be evaluated on the entire independent synthetic source view. -/
theorem rspSyntheticCallbacks_polytime (V : ClassicalVerifier) (h : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (x later : Str) (rows : List (Str × Str)) (bell tail : Str),
        let request := tup [x,later,tup (rows.map (fun r => tup [r.1,r.2])),bell,tail]
        next request = V.next (rspSyntheticView x later rows bell tail) ∧
        output request = encOpt (V.output (rspSyntheticView x later rows bell tail)) := by
  obtain ⟨view,hView,hSpec⟩ := rspSyntheticView_polytime
  refine ⟨V.next ∘ view,(fun w => encOpt (V.output w)) ∘ view,h.1.comp hView,h.2.1.comp hView,?_⟩
  intro x later rows bell tail request
  exact ⟨congrArg V.next (hSpec x later rows bell tail),
    congrArg (fun w => encOpt (V.output w)) (hSpec x later rows bell tail)⟩

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPProtectedSyntheticCallbacks


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic
attribute [local irreducible] rspProtectedAdviceRows rspProtectedPreparationWord rspSyntheticView

private def cvqcPrivate21_frameAttemptRow (r : Str × Str) : Str := tup [r.1,r.2]

private theorem cvqcPrivate21_appendSelectedCallbacks_polytime (V : ClassicalVerifier) (h : V.IsPPT)
    (select : Str → Str) (hSelect : PolyTimeComputable select) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (x later encoded : Str) (active padding : List (Str × Str)) (bell tail : Str),
        select encoded = tup (active.map cvqcPrivate21_frameAttemptRow) →
        let request := tup [x,later,encoded,tup (padding.map cvqcPrivate21_frameAttemptRow),bell,tail]
        next request = V.next (rspSyntheticView x later (active++padding) bell tail) ∧
        output request = encOpt (V.output (rspSyntheticView x later (active++padding) bell tail)) := by
  obtain ⟨run,done,hRun,hDone,hCallbacks⟩ := rspSyntheticCallbacks_polytime V h
  choose field hField hf using (fun i : Fin 6 => tupField_polytime i)
  let selected (w : Str) := select (field 2 w)++field 3 w
  have hSelected : PolyTimeComputable selected := (hSelect.comp (hField 2)).append (hField 3)
  let pack (w : Str) := tup [field 0 w,field 1 w,selected w,field 4 w,field 5 w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [field 0,field 1,selected,field 4,field 5]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hSelected
    · exact hField 4
    · exact hField 5
  refine ⟨run ∘ pack,done ∘ pack,hRun.comp hPack,hDone.comp hPack,?_⟩
  intro x later encoded active padding bell tail hSelectAt request
  let a : Fin 6 → Str := ![x,later,encoded,tup (padding.map cvqcPrivate21_frameAttemptRow),bell,tail]
  have ha : request = tup (List.ofFn a) := rfl
  have hFieldAt (i : Fin 6) : field i request = a i := (congrArg (field i) ha).trans (hf i a)
  have hSelectedAt : selected request = tup ((active++padding).map cvqcPrivate21_frameAttemptRow) := by
    unfold selected
    rw [hFieldAt 2,hFieldAt 3]
    change select encoded++tup (padding.map cvqcPrivate21_frameAttemptRow) = _
    rw [hSelectAt]
    simp only [List.map_append,tup,List.flatMap_append]
  have hPackAt : pack request = tup [x,later,tup ((active++padding).map cvqcPrivate21_frameAttemptRow),bell,tail] := by
    unfold pack
    rw [hFieldAt 0,hFieldAt 1,hSelectedAt,hFieldAt 4,hFieldAt 5]
    rfl
  change run (pack request) = _ ∧ done (pack request) = _
  rw [hPackAt]
  exact hCallbacks x later (active++padding) bell tail

/-- Fixed advice and padding surround the protected retained rows. The
remaining fields are the original Bell reply and later transcript. -/
noncomputable def rspProtectedSyntheticRequest (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (rows : List RSPRetainedPreparation)
    (padding : List (Str × Str)) (bell tail : Str) : Str :=
  let advice := tup (rspProtectedAdviceRows (fun a b => cvqcPrivate21_frameAttemptRow (payload a b)))
  let measured := tup (rows.map rspProtectedPreparationWord)
  tup [x,later,selfDelim advice++measured,tup (padding.map cvqcPrivate21_frameAttemptRow),bell,tail]

/-- Run the verifier after the Bell reply using measured protected
labels, an independent advice header, fixed padding after the retained
bank, and the actual later tape and report fields. -/
theorem rspProtectedSyntheticCallbacks_polytime (V : ClassicalVerifier) (h : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (x later : Str) (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str)
        (rows : List RSPRetainedPreparation) (padding : List (Str × Str)) (bell tail : Str),
        let request := rspProtectedSyntheticRequest x later payload rows padding bell tail
        let selected := rows.map (fun row => payload row.axes row.label)++padding
        next request = V.next (rspSyntheticView x later selected bell tail) ∧
        output request = encOpt (V.output (rspSyntheticView x later selected bell tail)) := by
  obtain ⟨select,hSelect,hs⟩ := rspProtectedAdviceRows_polytime
  obtain ⟨next,output,hNext,hOut,hAt⟩ := cvqcPrivate21_appendSelectedCallbacks_polytime V h select hSelect
  refine ⟨next,output,hNext,hOut,?_⟩
  intro x later payload rows padding bell tail request selected
  let advice := tup (rspProtectedAdviceRows (fun a b => cvqcPrivate21_frameAttemptRow (payload a b)))
  let measured := tup (rows.map rspProtectedPreparationWord)
  have hSelected := hs (fun a b => cvqcPrivate21_frameAttemptRow (payload a b)) rows
  have hFrame : (rows.map fun row => cvqcPrivate21_frameAttemptRow (payload row.axes row.label)) =
      (rows.map fun row => payload row.axes row.label).map cvqcPrivate21_frameAttemptRow := by
    rw [List.map_map]
    rfl
  exact hAt x later (selfDelim advice++measured) (rows.map fun row => payload row.axes row.label) padding bell tail
    (hSelected.trans (congrArg tup hFrame))

private theorem cvqcPrivate21_mapFrame_length_le (rows : List (Str × Str)) (cap : ℕ)
    (h : ∀ row ∈ rows, row.1.length+row.2.length ≤ cap) :
    (tup (rows.map cvqcPrivate21_frameAttemptRow)).length ≤ rows.length*(4*cap+5) := by
  induction rows with
  | nil => simp [tup]
  | cons row rows ih =>
    have hHead := h row List.mem_cons_self
    have hTail := ih (fun z hz => h z (List.mem_cons_of_mem row hz))
    change (selfDelim (cvqcPrivate21_frameAttemptRow row)++tup (rows.map cvqcPrivate21_frameAttemptRow)).length ≤ (rows.length+1)*(4*cap+5)
    simp only [List.length_append,selfDelim_length,cvqcPrivate21_frameAttemptRow,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.add_mul,one_mul]
    change _ ≤ _ at hTail
    unfold tup at hTail
    omega

/-- All incoming classical work, including independent witness advice,
fits within a fixed affine bound in its five variable lengths. -/
theorem rspProtectedSyntheticRequest_length_le (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (rows : List RSPRetainedPreparation)
    (padding : List (Str × Str)) (bell tail : Str) (cap : ℕ)
    (hPayload : ∀ W b, (payload W b).1.length+(payload W b).2.length ≤ cap)
    (hPadding : ∀ row ∈ padding, row.1.length+row.2.length ≤ cap) :
    (rspProtectedSyntheticRequest x later payload rows padding bell tail).length ≤
      2*(x.length+later.length+2*((5^9*2^9)*(4*cap+5))+1+163*rows.length+
        (4*cap+5)*padding.length+bell.length+tail.length)+6 := by
  let advice := tup (rspProtectedAdviceRows (fun a b => cvqcPrivate21_frameAttemptRow (payload a b)))
  let measured := tup (rows.map rspProtectedPreparationWord)
  have hAdvice : advice.length ≤ (5^9*2^9)*(4*cap+5) := by
    have h (W : Fin 9 → Axis) (b : Qubits 9) : (cvqcPrivate21_frameAttemptRow (payload W b)).length ≤ 2*cap+2 := by
      simp only [cvqcPrivate21_frameAttemptRow,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length]
      have he := hPayload W b
      omega
    have he := rspProtectedAdviceRows_word_length_le _ (2*cap+2) h
    rwa [show 2*(2*cap+2)+1 = 4*cap+5 by omega] at he
  have hMeasured : measured.length = 163*rows.length := rspProtectedPreparationWords_length rows
  have hPad := cvqcPrivate21_mapFrame_length_le padding cap hPadding
  rw [Nat.mul_comm _ (4*cap+5)] at hPad
  unfold rspProtectedSyntheticRequest
  change (tup [x,later,selfDelim advice++measured,tup (padding.map cvqcPrivate21_frameAttemptRow),bell,tail]).length ≤ _
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length] at hPad ⊢
  omega

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagUntestedLog


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

/-- Replace only the private Bell tags by the untested `F` basis. The
computation sites, retained attempt positions, and test counters are unchanged. -/
def RSPAttemptLog.withUntestedTags (log : RSPAttemptLog) : RSPAttemptLog :=
  { log with retained := log.retained.map fun row =>
      { row with axes := Fin.cons (row.axes 0) (fun _ => F)
                 label := Fin.cons (row.label 0) (fun _ => false) } }

theorem RSPAttemptLog.withUntestedTags_computationLabels (log : RSPAttemptLog) :
    log.withUntestedTags.computationLabels = log.computationLabels := by
  simp only [RSPAttemptLog.withUntestedTags, RSPAttemptLog.computationLabels,
    ← List.map_reverse, List.map_map]
  rfl

theorem RSPAttemptLog.withUntestedTags_checks (log : RSPAttemptLog) (C₀ d K : ℕ) :
    rspAttemptChecks C₀ d K log.withUntestedTags = rspAttemptChecks C₀ d K log := by
  simp only [rspAttemptChecks, RSPAttemptLog.withUntestedTags, List.length_map]

theorem RSPAttemptLog.withUntestedTags_question (log : RSPAttemptLog) (r : ℕ) :
    rspVerifierTagMessage r log.withUntestedTags = rspVerifierTagMessage r log := by
  simp only [rspVerifierTagMessage, RSPAttemptLog.withUntestedTags, ← List.map_reverse, List.map_map]
  rfl

theorem RSPAttemptLog.withUntestedTags_retainedLabels (log : RSPAttemptLog) :
    log.withUntestedTags.retainedLabels = log.retainedLabels.map (fun p =>
      (Fin.cons (p.1 0) (fun _ => F), Fin.cons (p.2 0) (fun _ => false))) := by
  simp only [RSPAttemptLog.withUntestedTags, RSPAttemptLog.retainedLabels, ← List.map_reverse, List.map_map]
  rfl

private theorem RSPAttemptLog.cvqcPrivate22_withUntestedTags_label (log : RSPAttemptLog) (r : ℕ) [NeZero r]
    (hKeep : r*r ≤ log.retained.length) (p : RSPTagVertex r × Fin 8) :
    rspTagPrivateLabel r log.withUntestedTags p = (F,false) := by
  have hIndex : p.1.1.val*r+p.1.2.val < log.retained.reverse.length := by
    rw [← rspTagVertexOrder_index, List.length_reverse]
    exact (rspTagVertexOrder r p.1).isLt.trans_le hKeep
  simp only [rspTagPrivateLabel, RSPAttemptLog.withUntestedTags, ← List.map_reverse,
    List.getElem?_map, List.getElem?_eq_getElem hIndex, Option.map_some, Fin.cons_succ]

/-- A complete original Bell reply always passes when the retained private
records use the untested basis. No output coordinates are modified. -/
theorem RSPAttemptLog.withUntestedTags_bell (log : RSPAttemptLog) (r : ℕ) [NeZero r]
    (hKeep : r*r ≤ log.retained.length) (raw : Str) (hWidth : 8*r^2 ≤ raw.length) :
    rspTagReplyAccepted r log.withUntestedTags raw = true := by
  simp only [rspTagReplyAccepted, decide_eq_true hWidth, Bool.true_and, List.all_eq_true,
    List.mem_finRange, true_implies, RSPAttemptLog.cvqcPrivate22_withUntestedTags_label log r hKeep]
  intro x y i
  simp [rspTagEdgeAccepted, X, Y, Z, F, Fin.ext_iff]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCheckedTagLog


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

private def cvqcPrivate23_replaceSourceTags (tag : ℕ → Fin 8 → Option (Axis × Bool))
    (k : ℕ) (p : RSPRetainedPreparation) : RSPRetainedPreparation :=
  let f (i : Fin 8) := (tag k i).getD (p.axes i.succ, p.label i.succ)
  { p with axes := Fin.cons (p.axes 0) (fun i => (f i).1),
           label := Fin.cons (p.label 0) (fun i => (f i).2) }

private theorem cvqcPrivate23_mapIdx_preserve {A B : Type*} (f : ℕ → A → A) (g : A → B)
    (hf : ∀ i x, g (f i x) = g x) (L : List A) : (L.mapIdx f).map g = L.map g := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases L[i]? <;> simp only [Option.map_none, Option.map_some, hf]

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private noncomputable def cvqcPrivate23_rspCheckedTagAssignment
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)
    (p : RSPTagVertex r × Fin 8) : Option (Axis × Bool) :=
  let port := rspCheckedTagPort r S
  if h : p ∈ Set.range port then
    let i := (Equiv.ofInjective port port.injective).symm ⟨p,h⟩
    some (bif i.2 then (a i.1).2 else (a i.1).1)
  else none

private theorem cvqcPrivate23_rspCheckedTagAssignment_at
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)
    (i : Fin (Fintype.card (RSPCheckedTagEdge r S)) × Bool) :
    cvqcPrivate23_rspCheckedTagAssignment r S a (rspCheckedTagPort r S i) =
      some (bif i.2 then (a i.1).2 else (a i.1).1) := by
  unfold cvqcPrivate23_rspCheckedTagAssignment
  rw [dif_pos ⟨i,rfl⟩]
  simp only [show (⟨rspCheckedTagPort r S i, _⟩ :
      Set.range (rspCheckedTagPort r S)) = Equiv.ofInjective _ (rspCheckedTagPort r S).injective i from rfl,
    Equiv.symm_apply_apply]

private noncomputable def cvqcPrivate23_rspCheckedTagOrdinal
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)
    (k : ℕ) (j : Fin 8) : Option (Axis × Bool) :=
  if h : k < r*r then cvqcPrivate23_rspCheckedTagAssignment r S a ((rspTagVertexOrder r).symm ⟨k,h⟩,j) else none

/-- Change just the checked, pristine tag ports in the original log. The
attempt indices, test outcomes and computation labels remain fixed. -/
noncomputable def RSPAttemptLog.withCheckedTags (log : RSPAttemptLog)
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel) : RSPAttemptLog :=
  { log with retained := (log.retained.reverse.mapIdx (cvqcPrivate23_replaceSourceTags (cvqcPrivate23_rspCheckedTagOrdinal r S a))).reverse }

variable (log : RSPAttemptLog)
variable (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)

theorem RSPAttemptLog.withCheckedTags_question :
    rspVerifierTagMessage r (log.withCheckedTags r S a) = rspVerifierTagMessage r log := by
  simp only [rspVerifierTagMessage, RSPAttemptLog.withCheckedTags, List.reverse_reverse]
  rw [cvqcPrivate23_mapIdx_preserve (cvqcPrivate23_replaceSourceTags (cvqcPrivate23_rspCheckedTagOrdinal r S a))
    (fun kept => unary kept.attempt) (fun _ _ => rfl)]

theorem RSPAttemptLog.withCheckedTags_score (C₀ d K : ℕ) :
    rspAttemptChecks C₀ d K (log.withCheckedTags r S a) = rspAttemptChecks C₀ d K log := by
  simp only [rspAttemptChecks, RSPAttemptLog.withCheckedTags, List.length_reverse, List.length_mapIdx]

theorem RSPAttemptLog.withCheckedTags_computation :
    (log.withCheckedTags r S a).computationLabels = log.computationLabels := by
  simp only [RSPAttemptLog.computationLabels, RSPAttemptLog.withCheckedTags, List.reverse_reverse]
  exact cvqcPrivate23_mapIdx_preserve (cvqcPrivate23_replaceSourceTags (cvqcPrivate23_rspCheckedTagOrdinal r S a))
    rspComputationLabel (fun _ _ => rfl) _

theorem RSPAttemptLog.withCheckedTags_tag (hKeep : r*r ≤ log.retained.length)
    (p : RSPTagVertex r × Fin 8) :
    rspTagPrivateLabel r (log.withCheckedTags r S a) p =
      (cvqcPrivate23_rspCheckedTagAssignment r S a p).getD (rspTagPrivateLabel r log p) := by
  let j := rspTagVertexOrder r p.1
  have h : (rspTagVertexOrder r p.1).val < log.retained.reverse.length := by
    rw [List.length_reverse]
    exact j.isLt.trans_le hKeep
  unfold rspTagPrivateLabel RSPAttemptLog.withCheckedTags
  simp only [← rspTagVertexOrder_index r p.1, List.reverse_reverse, List.getElem?_mapIdx]
  rw [List.getElem?_eq_getElem h]
  simp only [Option.map_some, cvqcPrivate23_replaceSourceTags, Fin.cons_succ]
  have hOrdinal : cvqcPrivate23_rspCheckedTagOrdinal r S a j.val p.2 = cvqcPrivate23_rspCheckedTagAssignment r S a p := by
    unfold cvqcPrivate23_rspCheckedTagOrdinal
    rw [dif_pos j.isLt]
    change cvqcPrivate23_rspCheckedTagAssignment r S a ((rspTagVertexOrder r).symm (rspTagVertexOrder r p.1),p.2) = _
    rw [Equiv.symm_apply_apply, Prod.eta]
  rw [hOrdinal]

theorem RSPAttemptLog.withCheckedTags_tag_unchecked (hKeep : r*r ≤ log.retained.length)
    (p : RSPTagVertex r × Fin 8) (hp : p ∉ Set.range (rspCheckedTagPort r S)) :
    rspTagPrivateLabel r (log.withCheckedTags r S a) p = rspTagPrivateLabel r log p := by
  rw [RSPAttemptLog.withCheckedTags_tag r S log a hKeep]
  unfold cvqcPrivate23_rspCheckedTagAssignment
  rw [dif_neg hp]
  rfl

/-- The verifier's literal lookups on both sides of a checked edge read
the assigned private labels, at their original incidence coordinates. -/
theorem RSPAttemptLog.withCheckedTags_labels_at (hKeep : r*r ≤ log.retained.length)
    (i : Fin (Fintype.card (RSPCheckedTagEdge r S))) :
    let e := ((rspCheckedTagEdgeOrder r S) i).val
    rspTagPrivateLabel r (log.withCheckedTags r S a) (rspTagPort r (e,false)) = (a i).1 ∧
    rspTagPrivateLabel r (log.withCheckedTags r S a) (rspTagPort r (e,true)) = (a i).2 := by
  intro e
  change rspTagPrivateLabel r (log.withCheckedTags r S a) (rspCheckedTagPort r S (i,false)) = _ ∧
    rspTagPrivateLabel r (log.withCheckedTags r S a) (rspCheckedTagPort r S (i,true)) = _
  simp only [RSPAttemptLog.withCheckedTags_tag r S log a hKeep, cvqcPrivate23_rspCheckedTagAssignment_at, Option.getD_some]
  exact ⟨rfl,rfl⟩

/-- Splitting the actual original private label table and reloading
its checked labels reproduces the same original attempt log. -/
theorem RSPAttemptLog.withCheckedTags_original (log : RSPAttemptLog) :
    let a := (rspCheckedTagAssignments r S (rspTagPrivateLabel r log)).1
    log.withCheckedTags r S a = log := by
  intro a
  have hSame (p : RSPTagVertex r × Fin 8) :
      (cvqcPrivate23_rspCheckedTagAssignment r S a p).getD (rspTagPrivateLabel r log p) = rspTagPrivateLabel r log p := by
    by_cases hp : p ∈ Set.range (rspCheckedTagPort r S)
    · obtain ⟨⟨i,b⟩,rfl⟩ := hp
      rw [cvqcPrivate23_rspCheckedTagAssignment_at]
      have h := rspCheckedTagAssignments_pair r S (rspTagPrivateLabel r log) i
      change a i = _ at h
      rw [h]
      cases b <;> rfl
    · simp only [cvqcPrivate23_rspCheckedTagAssignment,dif_neg hp,Option.getD_none]
  have hMap : log.retained.reverse.mapIdx (cvqcPrivate23_replaceSourceTags (cvqcPrivate23_rspCheckedTagOrdinal r S a)) =
      log.retained.reverse := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_mapIdx]
    cases hRecord : log.retained.reverse[j]? with
    | none => rfl
    | some p =>
      simp only [Option.map_some,Option.some.injEq]
      have hTag (i : Fin 8) :
          (cvqcPrivate23_rspCheckedTagOrdinal r S a j i).getD (p.axes i.succ,p.label i.succ) = (p.axes i.succ,p.label i.succ) := by
        by_cases hj : j < r*r
        · let v := (rspTagVertexOrder r).symm (⟨j,hj⟩ : Fin (r*r))
          have hv : (rspTagVertexOrder r v).val = j := congrArg Fin.val ((rspTagVertexOrder r).apply_symm_apply _)
          have hAt : rspTagPrivateLabel r log (v,i) = (p.axes i.succ,p.label i.succ) := by
            unfold rspTagPrivateLabel
            simp only [← rspTagVertexOrder_index r v,hv,hRecord]
          rw [cvqcPrivate23_rspCheckedTagOrdinal,dif_pos hj,← hAt]
          exact hSame (v,i)
        · simp only [cvqcPrivate23_rspCheckedTagOrdinal,dif_neg hj,Option.getD_none]
      have hAxes : (cvqcPrivate23_replaceSourceTags (cvqcPrivate23_rspCheckedTagOrdinal r S a) j p).axes = p.axes := by
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        exact congrArg Prod.fst (hTag i)
      have hLabel : (cvqcPrivate23_replaceSourceTags (cvqcPrivate23_rspCheckedTagOrdinal r S a) j p).label = p.label := by
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        exact congrArg Prod.snd (hTag i)
      cases p
      simp only [cvqcPrivate23_replaceSourceTags] at *
      congr
  unfold RSPAttemptLog.withCheckedTags
  rw [hMap,List.reverse_reverse]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSyntheticAttemptRows


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic

private noncomputable def cvqcPrivate24_syntheticEquatorialChoice (a : Axis) : Fin 4 :=
  open Classical in
  if h : ∃ θ : Fin 4, RSPComputationMode.equatorial.axis θ = a then h.choose else 0

/-- Each table entry packages a genuine private coin row for the original
attempt decoder. The same equatorial seed works for either compatible
mode because the computational mode always uses Z. -/
noncomputable def RSPPreparedSourceAdvice.attemptCoins {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9) :
    RSPAttemptCoins S κ L bits :=
  ⟨seed,fun _ => false,(sampleRSPTagAxes_surjective bits (fun i => axes i.succ)).choose,
    (bitsEquivFin 2).symm (cvqcPrivate24_syntheticEquatorialChoice (axes 0)),A.keygen axes labels,A.encrypt axes labels⟩

theorem RSPPreparedSourceAdvice.attemptCoins_axes {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9)
    (mode : RSPComputationMode) (hMode : ∃ θ : Fin 4, mode.axis θ = axes 0) :
    let c := A.attemptCoins seed axes labels
    rspPreparationAxes mode (bitsEquivFin 2 c.equatorial) (sampleRSPTagAxes bits c.tags) = axes := by
  intro c
  have hTags : sampleRSPTagAxes bits c.tags = fun i => axes i.succ :=
    (sampleRSPTagAxes_surjective bits (fun i => axes i.succ)).choose_spec
  have hChoice : bitsEquivFin 2 c.equatorial = cvqcPrivate24_syntheticEquatorialChoice (axes 0) :=
    Equiv.apply_symm_apply (bitsEquivFin 2) _
  rw [hTags,hChoice]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [rspPreparationAxes_computation]
    cases mode with
    | computational => obtain ⟨θ,hθ⟩ := hMode; exact hθ
    | equatorial => exact (congrArg (RSPComputationMode.axis .equatorial)
        (dif_pos hMode : cvqcPrivate24_syntheticEquatorialChoice (axes 0) = hMode.choose)).trans hMode.choose_spec
  · exact rspPreparationAxes_tag ..

theorem RSPPreparedSourceAdvice.attemptCoins_decode {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9) :
    rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.prepare axes) (A.attemptCoins seed axes labels)
      (A.report axes labels) = List.ofFn labels := A.decoded axes labels

/-- The row contains both the original unframed coin block and the capped
first report. Its framing is the input expected by `rspSyntheticView`. -/
noncomputable def RSPPreparedSourceAdvice.attemptRow {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9) : Str × Str :=
  ((A.attemptCoins seed axes labels).rawWord,A.report axes labels)

private def cvqcPrivate24_syntheticPadLabel : (Fin 9 → Axis) × Qubits 9 := (fun _ => Z,fun _ => false)

private def cvqcPrivate24_syntheticAttemptLabel {N : ℕ} {modes : List RSPComputationMode}
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) (i : Fin N) :
    (Fin 9 → Axis) × Qubits 9 :=
  if h : i.val < modes.length then (axes ⟨i.val,h⟩,labels ⟨i.val,h⟩) else cvqcPrivate24_syntheticPadLabel

/-- Prepare one row for every source clock position. Only the first K
rows depend on protected measured labels. -/
noncomputable def RSPPreparedSourceAdvice.attemptRows {S : QFHEScheme} {κ L cap bits N : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) : List (Str × Str) :=
  List.ofFn fun i : Fin N =>
    let p := cvqcPrivate24_syntheticAttemptLabel (modes := modes) axes labels i
    A.attemptRow seed p.1 p.2

/-- The advice table selected by the measured labels packs the exact
original N-round source interaction, with the same retained labels. -/
theorem RSPPreparedSourceAdvice.attemptRows_exact {S : QFHEScheme} {κ L cap bits N C₀ d : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) (later : Str)
    (hK : modes.length ≤ N) (hSeed : rspChoosePreparation C₀ modes.length d seed = true)
    (hModes : ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0) :
    let rows := A.attemptRows (N := N) seed modes axes labels
    let tape := rows.flatMap Prod.fst++later
    let raw := rows.flatMap fun row => [row.2,[]]
    rows.length = N ∧ tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ raw.length = 2*N ∧
    (∀ r ∈ rows, r.2.length ≤ cap) ∧
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape raw
    log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) := by
  intro rows tape raw
  let atLabel := cvqcPrivate24_syntheticAttemptLabel (N := N) (modes := modes) axes labels
  let coins (i : Fin N) := A.attemptCoins seed (atLabel i).1 (atLabel i).2
  let reports (i : Fin N) := A.report (atLabel i).1 (atLabel i).2
  have hTape : tape = (List.ofFn coins).flatMap RSPAttemptCoins.rawWord++later := by
    change (List.ofFn (fun i => ((coins i).rawWord,reports i))).flatMap Prod.fst ++ later = _
    let pairs := List.ofFn (fun i => ((coins i).rawWord,reports i))
    have hw : pairs.map Prod.fst = (List.ofFn coins).map RSPAttemptCoins.rawWord := by
      simp only [pairs,List.map_ofFn,Function.comp_def]
    calc
      pairs.flatMap Prod.fst ++ later = (pairs.map Prod.fst).flatMap id ++ later := by
        rw [List.flatMap_map]
        rfl
      _ = _ := by rw [hw,List.flatMap_map]; rfl
  have hRaw : raw = (List.ofFn reports).flatMap (fun report => [report,[]]) := by
    change (List.ofFn (fun i => ((coins i).rawWord,reports i))).flatMap (fun row => [row.2,[]]) = _
    have hw : (List.ofFn (fun i => ((coins i).rawWord,reports i))).map Prod.snd = List.ofFn reports := List.map_ofFn
    rw [← hw,List.flatMap_map]
  have hTapeLen : ((List.ofFn coins).flatMap RSPAttemptCoins.rawWord).length = N*rspAttemptCoinWidth S κ L bits := by
    rw [rspAttemptCoins_rawWords_length,List.length_ofFn]
  refine ⟨List.length_ofFn,by rw [hTape,← hTapeLen,List.drop_left],?_,?_,?_⟩
  · have hf (ws : List Str) : (ws.flatMap (fun w => [w,[]])).length = 2*ws.length := by
      induction ws with
      | nil => simp
      | cons w ws ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
        omega
    rw [hRaw,hf,List.length_ofFn]
  · intro row hRow
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
    exact A.bounded (atLabel i).1 (atLabel i).2
  · have hLoaded (i : Fin N) : rspAttemptCoinsAt S κ L bits i.val tape = coins i := by
      let j : Fin (List.ofFn coins).length := Fin.cast List.length_ofFn.symm i
      rw [hTape]
      exact (rspAttemptCoinsAt_rawWords (List.ofFn coins) later j).trans (List.getElem_ofFn ..)
    rw [hRaw]
    apply rspPreparedPrefix_allKeeps_of_packed κ L bits C₀ d N modes (sourceFirstDecoder sourceCircuit.code) tape
      coins reports axes labels hK (fun _ => hSeed) ?_ ?_ hLoaded
    · intro i
      have hLabel : atLabel (Fin.castLE hK i) = (axes i,labels i) := dif_pos i.isLt
      change rspPreparationAxes modes[i] (bitsEquivFin 2 (A.attemptCoins seed _ _).equatorial)
        (sampleRSPTagAxes bits (A.attemptCoins seed _ _).tags) = axes i
      rw [hLabel]
      exact A.attemptCoins_axes seed (axes i) (labels i) modes[i] (hModes i)
    · intro i
      have hLabel : atLabel (Fin.castLE hK i) = (axes i,labels i) := dif_pos i.isLt
      change rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.prepare (axes i))
        (A.attemptCoins seed _ _) (A.report _ _) = List.ofFn (labels i)
      rw [hLabel]
      exact A.attemptCoins_decode seed (axes i) (labels i)

/-- Clock positions beyond the retained bank use the single fixed
independent fallback row, whose measured reply is never selected. -/
noncomputable def RSPPreparedSourceAdvice.attemptPadding {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (count : ℕ) : List (Str × Str) :=
  List.replicate count (A.attemptRow seed cvqcPrivate24_syntheticPadLabel.1 cvqcPrivate24_syntheticPadLabel.2)

/-- The first K synthetic rows are exactly the lookup of the protected
chronological rows. The remaining inputs are fixed for the instance. -/
theorem RSPPreparedSourceAdvice.attemptRows_eq_lookup {S : QFHEScheme} {κ L cap bits N : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (log : RSPAttemptLog) (hK : modes.length ≤ N)
    (hLog : log.retainedLabels = List.ofFn (fun i => (axes i,labels i))) :
    A.attemptRows (N := N) seed modes axes labels =
      (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++A.attemptPadding seed (N-modes.length) := by
  let active := List.ofFn (fun i : Fin modes.length => A.attemptRow seed (axes i) (labels i))
  have hActive : (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label) = active := by
    calc
      _ = log.retainedLabels.map (fun p => A.attemptRow seed p.1 p.2) := by
        simp only [RSPAttemptLog.retainedLabels,List.map_map,Function.comp_def]
      _ = active := by rw [hLog,List.map_ofFn]; rfl
  rw [hActive]
  apply List.ext_getElem
  · simp only [RSPPreparedSourceAdvice.attemptRows,List.length_ofFn,List.length_append,active,
      RSPPreparedSourceAdvice.attemptPadding,List.length_replicate]
    omega
  · intro i hi hRight
    let f (j : Fin N) := let p := cvqcPrivate24_syntheticAttemptLabel (modes := modes) axes labels j; A.attemptRow seed p.1 p.2
    have hf : i < (List.ofFn f).length := hi
    have hFin : i < N := by simpa only [List.length_ofFn] using hf
    have he : (A.attemptRows (N := N) seed modes axes labels)[i] = f ⟨i,hFin⟩ := List.getElem_ofFn (f := f) hf
    apply he.trans
    by_cases hFirst : i < modes.length
    · have ha : i < active.length := by simpa only [active,List.length_ofFn] using hFirst
      have hNth : active[i] = A.attemptRow seed (axes ⟨i,hFirst⟩) (labels ⟨i,hFirst⟩) := List.getElem_ofFn (f := fun j : Fin modes.length => A.attemptRow seed (axes j) (labels j)) ha
      rw [List.getElem_append_left ha,hNth]
      have hp : cvqcPrivate24_syntheticAttemptLabel (modes := modes) axes labels (⟨i,hFin⟩ : Fin N) = (axes ⟨i,hFirst⟩,labels ⟨i,hFirst⟩) := dif_pos hFirst
      exact congrArg (fun p => A.attemptRow seed p.1 p.2) hp
    · have ha : active.length ≤ i := by simpa only [active,List.length_ofFn] using Nat.le_of_not_gt hFirst
      rw [List.getElem_append_right ha]
      have hBound : i-active.length < (List.replicate (N-modes.length) (A.attemptRow seed cvqcPrivate24_syntheticPadLabel.1 cvqcPrivate24_syntheticPadLabel.2)).length := by
        simp only [List.length_replicate,active,List.length_ofFn]
        omega
      have hNth := List.getElem_replicate hBound
      have hp : cvqcPrivate24_syntheticAttemptLabel (modes := modes) axes labels (⟨i,hFin⟩ : Fin N) = cvqcPrivate24_syntheticPadLabel := dif_neg hFirst
      exact (congrArg (fun p => A.attemptRow seed p.1 p.2) hp).trans hNth.symm

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPSyntheticNativeRequest


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeTapeTemplate NativeFixedTranscript
attribute [local irreducible] rspProtectedAdviceRows

private noncomputable def cvqcPrivate25_protectedAxisTemplate {tape : ℕ} (axis : Axis) (wire : Fin tape) : Template tape :=
  literal ((rspProtectedAxisWord axis false).take 3) ++ [Sum.inr wire]

private theorem cvqcPrivate25_instantiate_protectedAxisTemplate {tape : ℕ} (axis : Axis) (wire : Fin tape) (a : Qubits tape) :
    instantiate a (cvqcPrivate25_protectedAxisTemplate axis wire) = rspProtectedAxisWord axis (a wire) := by
  let axisBits := List.ofFn ((bitsEquivFin 3).symm ⟨axis.val,by have h := axis.isLt; omega⟩)
  have hLen : axisBits.length = 3 := List.length_ofFn
  have hTake : (rspProtectedAxisWord axis false).take 3 = axisBits := by
    change (axisBits++[false]).take 3 = axisBits
    rw [← hLen,List.take_append_length]
  have hInst : instantiate a (literal axisBits ++ [Sum.inr wire]) = axisBits++[a wire] := by
    change instantiate a (literal axisBits) ++ [a wire] = _
    rw [instantiate_literal]
  unfold cvqcPrivate25_protectedAxisTemplate
  rw [hTake,hInst]
  rfl

/-- Each bank contributes its fixed axes and the actual nine measured
label wires. The attempt address is never copied into the synthetic view. -/
noncomputable def measuredProtectedLabelsTemplate {K tape : ℕ} (axes : Fin K → Fin 9 → Axis)
    (label : Fin K → Fin 9 → Fin tape) : Template tape :=
  tuple (List.ofFn fun i => tuple (List.ofFn fun j => cvqcPrivate25_protectedAxisTemplate (axes i j) (label i j)))

theorem instantiate_measuredProtectedLabelsTemplate {K tape : ℕ} (axes : Fin K → Fin 9 → Axis)
    (label : Fin K → Fin 9 → Fin tape) (attempt : Fin K → ℕ) (a : Qubits tape) :
    instantiate a (measuredProtectedLabelsTemplate axes label) =
      tup ((List.ofFn fun i => (⟨attempt i,axes i,fun j => a (label i j)⟩ : RSPRetainedPreparation)).map rspProtectedPreparationWord) := by
  unfold measuredProtectedLabelsTemplate
  simp only [instantiate_tuple,List.map_ofFn,Function.comp_def,cvqcPrivate25_instantiate_protectedAxisTemplate,rspProtectedPreparationWord]

/-- Build the request directly from its already framed private records.
This is the format read by the callback, even for malformed reports. -/
noncomputable def rspProtectedSyntheticRequestWord (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Str)
    (padding : List (Str × Str)) (bell tail : Str) : Str :=
  let frame (row : Str × Str) := tup [row.1,row.2]
  let header := selfDelim (tup (rspProtectedAdviceRows (fun a b => frame (payload a b))))
  tup [x,later,header++measured,tup (padding.map frame),bell,tail]

/-- Assemble the circuit's bounded-stack input from fixed instance
advice, actual measured label wires, the Bell reply and copied tail.
The advice and later private coins may be fixed before the CPA challenge. -/
noncomputable def rspProtectedSyntheticRequestTemplate {tape : ℕ} (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Template tape)
    (padding : List (Str × Str)) (bell tail : Template tape) : Template tape :=
  let frame (row : Str × Str) := tup [row.1,row.2]
  let header := selfDelim (tup (rspProtectedAdviceRows (fun a b => frame (payload a b))))
  tuple [literal x,literal later,literal header++measured,literal (tup (padding.map frame)),bell,tail]

theorem instantiate_rspProtectedSyntheticRequestTemplate_word {tape : ℕ} (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Template tape)
    (padding : List (Str × Str)) (bell tail : Template tape) (a : Qubits tape) :
    instantiate a (rspProtectedSyntheticRequestTemplate x later payload measured padding bell tail) =
      rspProtectedSyntheticRequestWord x later payload (instantiate a measured) padding (instantiate a bell) (instantiate a tail) := by
  have hAppend (l r : Template tape) : instantiate a (l++r) = instantiate a l++instantiate a r := List.map_append
  simp only [rspProtectedSyntheticRequestTemplate,rspProtectedSyntheticRequestWord,instantiate_tuple,List.map_cons,List.map_nil,
    hAppend,instantiate_literal]

theorem instantiate_rspProtectedSyntheticRequestTemplate {tape : ℕ} (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Template tape)
    (padding : List (Str × Str)) (bell tail : Template tape) (a : Qubits tape)
    (rows : List RSPRetainedPreparation) (hMeasured : instantiate a measured = tup (rows.map rspProtectedPreparationWord)) :
    instantiate a (rspProtectedSyntheticRequestTemplate x later payload measured padding bell tail) =
      rspProtectedSyntheticRequest x later payload rows padding (instantiate a bell) (instantiate a tail) := by
  rw [instantiate_rspProtectedSyntheticRequestTemplate_word,hMeasured]
  rfl

/-- The adaptive scheduler carries one private initial record. It
contains only protected labels and the Bell reply, with no challenge
secret or original encrypted source replies. -/
def protectedInitialRecord {tape : ℕ} (measured bell : Template tape) (a : Qubits tape) : Transcript :=
  [(instantiate a measured,instantiate a bell)]

/-- The synthetic continuation state is reconstructed from the private
initial record and the newly copied raw reports. -/
noncomputable def rspProtectedSyntheticReplayRequest (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (cap : ℕ) (records : Transcript) : Str :=
  let initial := records.getD 0 ([],[])
  let tail := replayTail true (records.drop 1)
  rspProtectedSyntheticRequestWord x later payload initial.1 padding initial.2
    (tup (tail.flatMap fun row => [row.1.take cap,row.2.take cap]))

/-- For each chronological round, the actual native input template is
exactly the synthetic request read from protected copied reports. -/
theorem instantiate_rspProtectedSyntheticReplayRequest {P : Prover} {tape : ℕ}
    (D : AdaptiveRawTape P tape) (next : Transcript → Str) (i cap : ℕ) (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (measured bell : Template tape) (a : Qubits tape) :
    instantiate a (rspProtectedSyntheticRequestTemplate x later payload measured padding bell (D.clippedReplyTailTemplate i cap)) =
      rspProtectedSyntheticReplayRequest x later payload padding cap (D.replay next (protectedInitialRecord measured bell) i a) := by
  let initial := protectedInitialRecord measured bell
  have hInitial (j : ℕ) : ((D.replay next initial j a).getD 0 ([],[])) = (instantiate a measured,instantiate a bell) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hp : 0 < (D.replay next initial j a).length := by
        rw [D.replay_length]
        change 0 < 1+j
        omega
      simp only [AdaptiveRawTape.replay,List.getD_eq_getElem?_getD,List.getElem?_append_left hp] at ⊢
      exact ih
  rw [instantiate_rspProtectedSyntheticRequestTemplate_word,D.instantiate_clippedReplyTailTemplate next initial i cap a]
  unfold rspProtectedSyntheticReplayRequest
  rw [hInitial i]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedModeCompatibility


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Each retained bank's axes are compatible with the prescribed mode
of its chronological rank, regardless of the first encrypted reply. -/
theorem rspIndexedLog_retainedLabels_mode {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) :
    let log := rspIndexedLog decode C₀ d modes coins reply N
    ∀ (i : Fin modes.length) (hi : i.val < log.retainedLabels.length),
      ∃ θ : Fin 4, modes[i].axis θ = (log.retainedLabels[i.val]'hi).1 0 := by
  intro log i hi
  let choose := rspIndexedChoice C₀ modes.length d coins
  let selected := rspKeptIndices choose modes.length N
  have hLen : i.val < selected.length := by
    simpa only [log,RSPAttemptLog.retainedLabels,rspIndexedLog,List.length_map,List.length_reverse] using hi
  let j := selected[i.val]
  let θ := bitsEquivFin 2 (coins j).equatorial
  let axes := rspPreparationAxes modes[i] θ (sampleRSPTagAxes bits (coins j).tags)
  have hRank := rspKeptIndices_rank choose modes.length N i.val hLen
  have hReq : rspIndexedRequest C₀ d modes coins j = .prepare axes := by
    have hCoin : rspChoosePreparation C₀ modes.length d (coins j).keep = true := hRank.2.1
    unfold rspIndexedRequest rspAttemptRequestAtCount
    rw [if_pos hCoin]
    change RSPAttemptRequest.prepare
      (rspPreparationAxes (modes.getD (rspKeptIndices choose modes.length j).length .computational)
        θ (sampleRSPTagAxes bits (coins j).tags)) = _
    rw [show (rspKeptIndices choose modes.length j).length = i.val from hRank.2.2,List.getD_eq_getElem _ _ i.isLt]
    rfl
  refine ⟨θ,?_⟩
  simp only [log,RSPAttemptLog.retainedLabels,rspIndexedLog,List.reverse_reverse,List.getElem_map]
  change modes[i].axis θ = (rspIndexedRetained decode C₀ d modes coins reply j).axes 0
  unfold rspIndexedRetained
  rw [hReq]
  rfl

/-- The compatibility required by a synthetic history comes from the
literal accepted log itself, with no extra restriction on the prover. -/
theorem rspVerifierAccepted_retainedLabels_mode (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (h : rspVerifierAccepted S κ L bits C₀ d r modes decode coins raw = true) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    ∃ axes : Fin modes.length → Fin 9 → Axis, ∃ labels : Fin modes.length → Qubits 9,
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) ∧
      ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0 := by
  intro log
  have hLen : log.retainedLabels.length = modes.length := by
    have h := rspVerifierAccepted_fullRetained S κ L bits C₀ d r modes decode coins raw h
    simpa only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse] using h
  let pair (i : Fin modes.length) : (Fin 9 → Axis) × Qubits 9 := log.retainedLabels[i.val]'(hLen.symm ▸ i.isLt)
  refine ⟨fun i => (pair i).1,fun i => (pair i).2,?_,?_⟩
  · apply List.ext_getElem
    · simp only [List.length_ofFn,hLen]
    · intro i hi hRight
      rw [List.getElem_ofFn]
  · intro i
    let property (l : RSPAttemptLog) :=
      ∀ hi : i.val < l.retainedLabels.length, ∃ θ : Fin 4, modes[i].axis θ = (l.retainedLabels[i.val]'hi).1 0
    have hForm : log = rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j coins)
        (fun j => (rspCompletedReplies raw).getD j ([],[])) (raw.length/2) := by
      unfold log
      rw [rspVerifierPrefixLog_eq_indexed]
    exact (congrArg property hForm).mpr
      (rspIndexedLog_retainedLabels_mode decode C₀ d (raw.length/2) modes _ _ i) (hLen.symm ▸ i.isLt)

end QSampVerif.HNTest

end


