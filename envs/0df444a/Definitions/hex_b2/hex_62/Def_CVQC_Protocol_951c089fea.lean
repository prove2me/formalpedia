-- Prove2me | Definitions.hex_b2.hex_62.Def_CVQC_Protocol_951c089fea
-- name    : CVQC_Protocol_951c089fea
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:40:06.082013+00:00
-- url     : https://prove2.me/theorems/b2620d95-21ff-5b29-8f2b-84290b12e908
-- title:
--   Front Parameters
-- statement:
--   - **Front Parameters.** Use a bounded fair tape for the source's rational draw probabilities.
--   - **Preparation Coin Widths.** Every run has its own gadget-order position, followed by its private priority bits and its private color bits.
--   - **Run Tape Program.** Read one run's private order bit, the priority words, and the colors from its fixed contiguous interval.
--   - **Run Plan Program.** Build one private plan table from its order, priorities, and colors. Every run of the roster uses the same provided permutation tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFrontParameters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontParameters.lean), [Lem_QSampVerif_ProtocolPreparationCoinWidths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationCoinWidths.lean), [Lem_QSampVerif_ProtocolRunTapeProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRunTapeProgram.lean), [Lem_QSampVerif_ProtocolRunPlanProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRunPlanProgram.lean), [Lem_QSampVerif_ProtocolRunPlanDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRunPlanDispatch.lean), [Lem_QSampVerif_ProtocolRosterPlans](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRosterPlans.lean), [Lem_QSampVerif_ProtocolCoinError](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCoinError.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontParameters.lean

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

import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFrontParameters


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Use a bounded fair tape for the source's rational draw probabilities. -/
def protocolCoinPrecision (μ : ℕ) : ℕ := μ^3+1

private theorem cvqcPrivate1_frontCap_program :
    HasProgram (fun a : Fin 5 → ℕ =>
      rspHonestMessageCap (a 0) (a 1) (a 2) (a 3) + a 4) := by
  let side := argument (0 : Fin 5)
  let n := argument (1 : Fin 5)
  have hTag : HasProgram (fun a : Fin 5 → ℕ => rspTagPacketBound (a 0) (a 1)) :=
    add (mul (constant 2) (add side (mul n (add (mul (constant 2) n) (constant 1))))) (constant 2)
  have hSquare : HasProgram (fun a : Fin 5 → ℕ => (a 0)^2) := by simpa only [pow_two] using mul side side
  exact add (add (add (add (add (add (argument 2) (constant questionCap)) hTag) (argument 3))
    (constant 9)) (mul (constant 8) hSquare)) (argument 4)

/-- The classical packet cap includes the source's largest possible
honest message and can be extended to cover the later native reports. -/
def protocolFrontCap (p : RSPPublicSetup) (source : PublicSource) (suffixCap : ℕ) : ℕ :=
  rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect)
    source.packetSize source.reports + suffixCap

theorem protocolFrontCap_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (p : RSPPublicSetup) (source : PublicSource) (suffixCap : ℕ),
      f (tup [p.encode,source.serialInput,unary suffixCap]) =
        unary (protocolFrontCap p source suffixCap) := by
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  choose config hConfig hC using (fun i : Fin 5 => tupField_polytime i)
  choose source hSource hS using (fun i : Fin 6 => tupField_polytime i)
  let first : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2]
  have hFirst (i : Fin 3) : HasProgram (first i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨attempts,hAttempts,ha⟩ := reindex rspAttemptCount_program first hFirst
  obtain ⟨cap,hCap,hc⟩ := cvqcPrivate1_frontCap_program
  let fields := [config 1 ∘ field 0,attempts ∘ config 0 ∘ field 0,source 3 ∘ field 1,source 2 ∘ field 1,field 2]
  have hFields : PolyTimeComputable (fun w => tup (fields.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact (hConfig 1).comp (hField 0)
    · exact hAttempts.comp ((hConfig 0).comp (hField 0))
    · exact (hSource 3).comp (hField 1)
    · exact (hSource 2).comp (hField 1)
    · exact hField 2
  refine ⟨fun w => cap (tup (fields.map fun g => g w)),hCap.comp hFields,?_⟩
  intro p d suffixCap
  let w := tup [p.encode,d.serialInput,unary suffixCap]
  have hFieldsEq (i : Fin 3) : field i w = (![p.encode,d.serialInput,unary suffixCap] : Fin 3 → Str) i :=
    hF i ![p.encode,d.serialInput,unary suffixCap]
  have hN : attempts (config 0 (field 0 w)) = unary (rspAttemptCount p.calibration p.modes.length p.defect) := by
    rw [show field 0 w = p.encode from hFieldsEq 0,show config 0 p.encode = input p.numerals from hC 0 p.fields,ha]
    rfl
  have hR : config 1 (field 0 w) = unary p.side := by
    rw [show field 0 w = p.encode from hFieldsEq 0]
    exact hC 1 p.fields
  have hPacket : source 3 (field 1 w) = unary d.packetSize := by
    rw [show field 1 w = d.serialInput from hFieldsEq 1]
    exact hS 3 ![unary d.data,unary d.gates,unary d.reports,unary d.packetSize,unary d.circuit.k,d.circuit.code]
  have hReport : source 2 (field 1 w) = unary d.reports := by
    rw [show field 1 w = d.serialInput from hFieldsEq 1]
    exact hS 2 ![unary d.data,unary d.gates,unary d.reports,unary d.packetSize,unary d.circuit.k,d.circuit.code]
  change cap (tup (fields.map fun g => g w)) = _
  simp only [fields,List.map_cons,List.map_nil,Function.comp_apply,hR,hN,hPacket,hReport,
    show field 2 w = unary suffixCap from hFieldsEq 2]
  exact hc ![p.side,rspAttemptCount p.calibration p.modes.length p.defect,d.packetSize,d.reports,suffixCap]

/-- Public code, QFHE requests, source dimensions, and the resource-specific
MBQC geometry of the concrete target. The padded modes used to determine
the cap contain only public size information. -/
noncomputable def protocolFrontParameters (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ) : Str :=
  let μ := protocolScale lam C.encode.length
  let ds := protocolPreparationGeometry lam C
  let p := rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0 ds source.circuit.code
  tup [unary μ,unary (8*μ),unary (μ^b),unary protocolSourceDepth,unary (protocolCoinPrecision μ),
    unary (protocolFrontCap p source suffixCap),tup (ds.map MBQCDimensions.code),source.circuit.code]

/-- Use the supplied source family to set the common preparation geometry
and the message capacity for both preparation and the continuation. -/
theorem protocolFrontParametersFromSource_polytime {S : QFHEScheme} (b : ℕ)
    (family : ℕ → TargetCircuit → PublicSource) {source : Str → Str} (hSource : PolyTimeComputable source)
    (hs : ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let d := family lam C
      source (commonInput lam C) = d.serialInput ∧ d.circuit = sourceCircuit ∧
        SourcePacketsFit S (μ^b) protocolSourceDepth d.packetSize d.data d.gates d.reports)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C,
        f (commonInput lam C) = protocolFrontParameters (family lam C) b lam C (suffix (commonInput lam C)).length := by
  obtain ⟨request,hRequest,hr⟩ := protocolSourceRequest_polytime b
  obtain ⟨scale,hScale,hμ⟩ := protocolScale_polytime
  obtain ⟨native,hNative,hn⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨geo,hGeo,hg⟩ := protocolPreparationGeometry_polytime
  obtain ⟨setup,hSetup,hSet⟩ := rspSetupFromPublicGeometry_polytime
  obtain ⟨cap,hCap,hc⟩ := protocolFrontCap_polytime
  obtain ⟨defectField,hDefectField,hDefectAt⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨cutoffField,hCutoffField,hCutoffAt⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨securityField,hSecurityField,hSecurityAt⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨levelField,hLevelField,hLevelAt⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨code,hCode,hcCode⟩ := tupField_polytime (5 : Fin 6)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let defect := defectField ∘ native
  let κ := securityField ∘ request
  let level := levelField ∘ request
  let bits := inc ∘ cutoffField ∘ native
  let evalCode := code ∘ source
  let null := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hNull : PolyTimeComputable null := StringTransducers.rewriteBits_polytime ..
  let base (w : Str) := tup [scale w,defect w,κ w,level w,bits w,null w,geo w,evalCode w]
  have hDefect : PolyTimeComputable defect := hDefectField.comp hNative
  have hκ : PolyTimeComputable κ := hSecurityField.comp hRequest
  have hLevel : PolyTimeComputable level := hLevelField.comp hRequest
  have hBits : PolyTimeComputable bits := hInc.comp (hCutoffField.comp hNative)
  have hEvalCode : PolyTimeComputable evalCode := hCode.comp hSource
  have hBase : PolyTimeComputable base := by
    apply tuple_polytime [scale,defect,κ,level,bits,null,geo,evalCode]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hScale
    · exact hDefect
    · exact hκ
    · exact hLevel
    · exact hBits
    · exact hNull
    · exact hGeo
    · exact hEvalCode
  let padding := (fun w : Str => unary w.length) ∘ suffix
  have hPadding : PolyTimeComputable padding := unaryLength_polytime.comp hSuffix
  let capInput (w : Str) := tup [setup (base w),source w,padding w]
  have hCapInput : PolyTimeComputable capInput := by
    apply tuple_polytime [setup ∘ base,source,padding]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSetup.comp hBase
    · exact hSource
    · exact hPadding
  refine ⟨fun w => tup [scale w,defect w,κ w,level w,bits w,cap (capInput w),geo w,evalCode w],?_,?_⟩
  · apply tuple_polytime [scale,defect,κ,level,bits,cap ∘ capInput,geo,evalCode]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hScale
    · exact hDefect
    · exact hκ
    · exact hLevel
    · exact hBits
    · exact hCap.comp hCapInput
    · exact hGeo
    · exact hEvalCode
  · intro lam C
    let w := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let d := family lam C
    have hSourceEq : source w = d.serialInput := (hs lam C).1
    let v := Nat.clog 3 (μ^3)
    let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let rq := sourceRequest (μ^b) protocolSourceDepth
    let ds := protocolPreparationGeometry lam C
    have hScaleEq : scale w = unary μ := hμ lam C
    let tail := [unary ell,unary v,unary (3^v),unary (7^v),unary (4^ell),unary (14^ell)]
    have hNativeEq : native w = tup ([unary (8*μ),unary (256*(8*μ)),unary (μ^3)] ++ tail) := hn lam C
    have hDefEq : defect w = unary (8*μ) := by
      change defectField (native w) = _
      rw [hNativeEq]
      exact hDefectAt [] rfl (unary (8*μ)) (tup ([unary (256*(8*μ)),unary (μ^3)] ++ tail))
    have hKEq : κ w = unary (μ^b) := by
      change securityField (request w) = _
      rw [show request w = rq.serialInput from hr lam C]
      exact hSecurityAt [] rfl (unary rq.security)
        (tup [unary rq.level,unary rq.plaintextSize,unary rq.circuit.k,rq.circuit.code])
    have hLEq : level w = unary protocolSourceDepth := by
      change levelField (request w) = _
      rw [show request w = rq.serialInput from hr lam C]
      have hFrame : rq.serialInput = tup [unary rq.security] ++ selfDelim (unary rq.level) ++
          tup [unary rq.plaintextSize,unary rq.circuit.k,rq.circuit.code] := by
        simp [Request.serialInput,tup,List.append_assoc]
      rw [hFrame]
      exact hLevelAt [unary rq.security] rfl (unary rq.level)
        (tup [unary rq.plaintextSize,unary rq.circuit.k,rq.circuit.code])
    have hCutEq : cutoffField (native w) = unary (μ^3) := by
      rw [hNativeEq]
      have hSplit : tup ([unary (8*μ),unary (256*(8*μ)),unary (μ^3)] ++ tail) =
          tup [unary (8*μ),unary (256*(8*μ))] ++ selfDelim (unary (μ^3)) ++ tup tail := by
        simp [tup,List.append_assoc]
      rw [hSplit]
      exact hCutoffAt [unary (8*μ),unary (256*(8*μ))] rfl (unary (μ^3)) (tup tail)
    have hPEq : bits w = unary (protocolCoinPrecision μ) := by
      change inc (cutoffField (native w)) = _
      rw [hCutEq]
      simp [inc,StringTransducers.rewriteBits,unary,protocolCoinPrecision,List.replicate_succ]
    have hNullEq : null w = unary 0 := by simp [null,StringTransducers.rewriteBits,unary]
    have hCodeEq : evalCode w = d.circuit.code := by
      change code (source w) = _
      rw [hSourceEq]
      exact hcCode ![unary d.data,unary d.gates,unary d.reports,unary d.packetSize,unary d.circuit.k,d.circuit.code]
    have hGeoEq : geo w = tup (ds.map MBQCDimensions.code) := hg lam C
    have hCapEq : cap (capInput w) =
        unary (protocolFrontCap
          (rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0 ds d.circuit.code)
          d (suffix w).length) := by
      let p := rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth
        (protocolCoinPrecision μ) 0 ds d.circuit.code
      have hBaseEq : setup (base w) = p.encode := by
        change setup (tup [scale w,defect w,κ w,level w,bits w,null w,geo w,evalCode w]) = _
        rw [hScaleEq,hDefEq,hKEq,hLEq,hPEq,hNullEq,hCodeEq,hGeoEq]
        exact hSet μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0 ds d.circuit.code
      change cap (tup [setup (base w),source w,unary (suffix w).length]) = _
      rw [hBaseEq,hSourceEq]
      exact hc p d (suffix w).length
    change tup [scale w,defect w,κ w,level w,bits w,cap (capInput w),geo w,evalCode w] = _
    rw [hScaleEq,hDefEq,hKEq,hLEq,hPEq,hCapEq,hCodeEq,hGeoEq]
    rfl

theorem protocolFrontParametersWithSource_polytime {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (family : ℕ → TargetCircuit → PublicSource) (f encodeSource : Str → Str),
      PolyTimeComputable f ∧ PolyTimeComputable encodeSource ∧
      ∀ lam C,
        let μ := protocolScale lam C.encode.length
        let source := family lam C
        f (commonInput lam C) = protocolFrontParameters source b lam C (suffix (commonInput lam C)).length ∧
          source.circuit = sourceCircuit ∧
          SourcePacketsFit S (μ^b) protocolSourceDepth source.packetSize source.data source.gates source.reports ∧
          encodeSource (commonInput lam C) = source.serialInput := by
  obtain ⟨family,source,hSource,hs⟩ := protocolSourcePublicFamily hS b
  obtain ⟨f,hF,h⟩ := protocolFrontParametersFromSource_polytime b family hSource hs hSuffix
  refine ⟨family,f,source,hF,hSource,fun lam C => ?_⟩
  obtain ⟨hEncode,hCircuit,hFit⟩ := hs lam C
  exact ⟨h lam C,hCircuit,hFit,hEncode⟩

theorem protocolFrontParameters_polytime {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (family : ℕ → TargetCircuit → PublicSource) (f : Str → Str), PolyTimeComputable f ∧
      ∀ lam C,
        let μ := protocolScale lam C.encode.length
        let source := family lam C
        f (commonInput lam C) = protocolFrontParameters source b lam C (suffix (commonInput lam C)).length ∧
          source.circuit = sourceCircuit ∧
          SourcePacketsFit S (μ^b) protocolSourceDepth source.packetSize source.data source.gates source.reports := by
  obtain ⟨family,f,_,hf,_,h⟩ := protocolFrontParametersWithSource_polytime hS b hSuffix
  exact ⟨family,f,hf,fun lam C => ⟨(h lam C).1,(h lam C).2.1,(h lam C).2.2.1⟩⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationCoinWidths


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def preparationRunCoinWidth (k : PreparationTreeKind) (ell bits : ℕ) : ℕ :=
  let n := k.copies ell
  1+n*(2*n+bits)+n

/-- Every run has its own gadget-order position, followed by its private
priority bits and its private color bits. -/
def preparationRunTapeFromWord (k : PreparationTreeKind) (ell bits : ℕ) (w : Str) :
    PreparationRunTape k ell bits where
  order := w.getD 0 false
  priorities i := w.getD (1+i.val) false
  colors i := w.getD (1+k.copies ell*(2*k.copies ell+bits)+i.val) false

private theorem cvqcPrivate2_preparationRunCoinWidth_program :
    HasProgram (fun a : Fin 4 → ℕ =>
      let leaves := if 0 < a 3 then a 1 else a 0
      let copies := 2*leaves
      1+copies*(2*copies+a 2)+copies) := by
  let leaves := ifLt (constant 0) (argument (3 : Fin 4)) (argument 1) (argument 0)
  let copies := mul (constant 2) leaves
  exact add (add (constant 1) (mul copies (add (mul (constant 2) copies) (argument 2)))) copies

private theorem cvqcPrivate2_coinWidth_byJob_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ ell bits (k : PreparationTreeKind),
      f (tup [tup [unary (4^ell),unary (14^ell),unary bits],k.code]) = unary (preparationRunCoinWidth k ell bits) := by
  obtain ⟨kind,hKind,hk⟩ := preparationKindData_polytime
  obtain ⟨width,hWidth,hw⟩ := cvqcPrivate2_preparationRunCoinWidth_program
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let flag := field 2 ∘ kind ∘ pair 1
  have hFlag : PolyTimeComputable flag := (hField 2).comp (hKind.comp (hPair 1))
  let data (w : Str) := pair 0 w ++ selfDelim (flag w)
  have hData : PolyTimeComputable data := (hPair 0).append (StringTransducers.selfDelim_polytime.comp hFlag)
  refine ⟨width ∘ data,hWidth.comp hData,?_⟩
  intro ell bits k
  let a := tup [unary (4^ell),unary (14^ell),unary bits]
  let w := tup [a,k.code]
  let d (k : PreparationTreeKind) : Fin 4 → ℕ := ![4^ell,14^ell,bits,if k = .ccz then 1 else 0]
  have hD : data w = input (d k) := by
    change pair 0 w ++ selfDelim (field 2 (kind (pair 1 w))) = _
    rw [show pair 0 w = a from hP 0 ![a,k.code],show pair 1 w = k.code from hP 1 ![a,k.code],hk]
    have hFieldEq : field 2 (input (preparationKindData k)) = unary (if k = .ccz then 1 else 0) :=
      hF 2 (fun i => unary (preparationKindData k i))
    rw [hFieldEq]
    simp only [a,d,input,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
      tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  change width (data w) = _
  rw [hD,hw]
  cases k <;> rfl

/-- Compile one width record per preparation job, in the same order as
its geometry and eventual bank of terminal keys. -/
theorem preparationCoinWidthTable_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ ell bits jobs,
      f (selfDelim (tup [unary (4^ell),unary (14^ell),unary bits]) ++ preparationJobsCode jobs) =
        tup (jobs.map fun k => unary (preparationRunCoinWidth k ell bits)) := by
  obtain ⟨width,hWidth,hw⟩ := cvqcPrivate2_coinWidth_byJob_polytime
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ :=
    StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hWidth)
  refine ⟨map ∘ join,hMap.comp hJoin,?_⟩
  intro ell bits jobs
  change map (join (selfDelim _ ++ tup (jobs.map PreparationTreeKind.code))) = _
  rw [hj,hm,List.flatMap_map,List.flatMap_map]
  change jobs.flatMap (fun k => selfDelim (width (tup [tup [unary (4^ell),unary (14^ell),unary bits],k.code]))) = _
  rw [List.flatMap_congr (fun k _ => congrArg selfDelim (hw ell bits k))]
  simp only [tup,List.flatMap_map]

def protocolPreparationCoinWidths (lam : ℕ) (C : TargetCircuit) : List ℕ :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := 3*7^v
  n*(2*n+bits) :: (protocolPreparationJobs lam C).map (fun k => preparationRunCoinWidth k ell bits)


def preparationTapeHeader (μ : ℕ) : Str :=
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  tup [unary (7^v),unary (HNTest.NativeMeasurement.protocolCoinPrecision μ),unary (4^ell),unary (14^ell)]

private theorem cvqcPrivate2_preparationTapeHeader_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ μ,
      f (protocolNativeParameterWord μ) = preparationTapeHeader μ := by
  obtain ⟨block,hBlock,hb⟩ := TupleFieldEmitter.extractField_polytime 6
  obtain ⟨cube,hCube,hc⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨four,hFour,h4⟩ := TupleFieldEmitter.extractField_polytime 7
  obtain ⟨fourteen,hFourteen,h14⟩ := TupleFieldEmitter.extractField_polytime 8
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [block w,inc (cube w),four w,fourteen w],?_,?_⟩
  · apply tuple_polytime [block,inc ∘ cube,four,fourteen]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hBlock
    · exact hInc.comp hCube
    · exact hFour
    · exact hFourteen
  · intro μ
    let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let v := Nat.clog 3 (μ^3)
    let preceding := [unary (8*μ),unary (256*(8*μ)),unary (μ^3),unary ell,unary v,unary (3^v)]
    let size := unary (7^v)
    let quad := unary (4^ell)
    let many := unary (14^ell)
    let w := protocolNativeParameterWord μ
    have hw : w = tup (preceding ++ [size,quad,many]) := rfl
    have hBeq : block w = size := by
      rw [hw,show tup (preceding ++ [size,quad,many]) = tup preceding ++ selfDelim size ++ tup [quad,many] by
        simp [tup,List.append_assoc]]
      exact hb preceding rfl size (tup [quad,many])
    have hCeq : cube w = unary (μ^3) := by
      rw [show w = tup [unary (8*μ),unary (256*(8*μ))] ++ selfDelim (unary (μ^3)) ++
          tup [unary ell,unary v,unary (3^v),size,quad,many] by simp [w,protocolNativeParameterWord,ell,v,size,quad,many,tup,List.append_assoc]]
      exact hc [unary (8*μ),unary (256*(8*μ))] rfl (unary (μ^3)) _
    have h4eq : four w = quad := by
      rw [hw,show tup (preceding ++ [size,quad,many]) = tup (preceding ++ [size]) ++ selfDelim quad ++ tup [many] by
        simp [tup,List.append_assoc]]
      exact h4 (preceding ++ [size]) rfl quad (tup [many])
    have h14eq : fourteen w = many := by
      rw [hw,show tup (preceding ++ [size,quad,many]) = tup (preceding ++ [size,quad]) ++ selfDelim many ++ [] by
        simp [tup,List.append_assoc]]
      exact h14 (preceding ++ [size,quad]) rfl many []
    change tup [block w,inc (cube w),four w,fourteen w] = _
    rw [hBeq,hCeq,h4eq,h14eq]
    simp [preparationTapeHeader,HNTest.NativeMeasurement.protocolCoinPrecision,v,ell,size,quad,many,
      inc,StringTransducers.rewriteBits,unary,List.replicate_succ]

theorem protocolPreparationTapeHeader_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = preparationTapeHeader (protocolScale lam C.encode.length) := by
  obtain ⟨params,hParams,hp⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨header,hHeader,hh⟩ := cvqcPrivate2_preparationTapeHeader_polytime
  refine ⟨header ∘ params,hHeader.comp hParams,?_⟩
  intro lam C
  change header (params (commonInput lam C)) = _
  rw [hp,hh]

set_option maxHeartbeats 4000000 in
/-- The shared permutation tape is followed by one private interval for
every run of the exact target-dependent preparation roster. -/
theorem protocolPreparationCoinWidths_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((protocolPreparationCoinWidths lam C).map unary) := by
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨widths,hWidths,hw⟩ := preparationCoinWidthTable_polytime
  obtain ⟨widthField,hWidthField,hWf⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨precisionField,hPrecisionField,hPf⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨fourField,hFourField,h4f⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨fourteenField,hFourteenField,h14f⟩ := TupleFieldEmitter.extractField_polytime 3
  let codeWidth := widthField ∘ header
  let precision := precisionField ∘ header
  let four := fourField ∘ header
  let fourteen := fourteenField ∘ header
  have hCodeWidth : PolyTimeComputable codeWidth := hWidthField.comp hHeader
  have hPrecision : PolyTimeComputable precision := hPrecisionField.comp hHeader
  have hFour : PolyTimeComputable four := hFourField.comp hHeader
  have hFourteen : PolyTimeComputable fourteen := hFourteenField.comp hHeader
  let block := mul (constant 3) (argument (0 : Fin 2))
  obtain ⟨perm,hPerm,hp⟩ := mul block (add (mul (constant 2) block) (argument 1))
  let permWidth (w : Str) := selfDelim (perm (tup [codeWidth w,precision w]))
  have hPermWidth : PolyTimeComputable permWidth :=
    StringTransducers.selfDelim_polytime.comp (hPerm.comp (hCodeWidth.tup2 hPrecision))
  let counts (w : Str) := tup [four w,fourteen w,precision w]
  have hCounts : PolyTimeComputable counts := by
    apply tuple_polytime [four,fourteen,precision]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hFour
    · exact hFourteen
    · exact hPrecision
  let runs (w : Str) := widths (selfDelim (counts w) ++ jobs w)
  have hRuns : PolyTimeComputable runs :=
    hWidths.comp ((StringTransducers.selfDelim_polytime.comp hCounts).append hJobs)
  refine ⟨fun w => permWidth w ++ runs w,hPermWidth.append hRuns,?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := 3*7^v
  let w := commonInput lam C
  let b0 := unary (7^v)
  let b1 := unary bits
  let b2 := unary (4^ell)
  let b3 := unary (14^ell)
  have hHeaderEq : header w = tup [b0,b1,b2,b3] := hh lam C
  have h0 : codeWidth w = b0 := by
    change widthField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [] ++ selfDelim b0 ++ tup [b1,b2,b3] by
      simp only [tup,List.flatMap_cons,List.flatMap_nil,List.nil_append]]
    exact hWf [] rfl b0 (tup [b1,b2,b3])
  have h1 : precision w = b1 := by
    change precisionField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [b0] ++ selfDelim b1 ++ tup [b2,b3] by simp [tup,List.append_assoc]]
    exact hPf [b0] rfl b1 (tup [b2,b3])
  have h2 : four w = b2 := by
    change fourField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [b0,b1] ++ selfDelim b2 ++ tup [b3] by simp [tup,List.append_assoc]]
    exact h4f [b0,b1] rfl b2 (tup [b3])
  have h3 : fourteen w = b3 := by
    change fourteenField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [b0,b1,b2] ++ selfDelim b3 ++ [] by simp [tup,List.append_assoc]]
    exact h14f [b0,b1,b2] rfl b3 []
  have hFirst : permWidth w = selfDelim (unary (n*(2*n+bits))) := by
    change selfDelim (perm (tup [codeWidth w,precision w])) = _
    rw [h0,h1]
    exact congrArg selfDelim (hp ![7^v,bits])
  have hSuffix : runs w = tup ((protocolPreparationJobs lam C).map fun k => unary (preparationRunCoinWidth k ell bits)) := by
    change widths (selfDelim (tup [four w,fourteen w,precision w]) ++ jobs (commonInput lam C)) = _
    rw [h2,h3,h1,hj]
    exact hw ell bits (protocolPreparationJobs lam C)
  change permWidth w ++ runs w = _
  rw [hFirst,hSuffix]
  change _ = tup (unary (n*(2*n+bits)) :: _)
  rw [show ∀ (x : Str) (xs : List Str), tup (x :: xs) = selfDelim x ++ tup xs from fun _ _ => rfl]
  rw [List.map_map]
  rfl

theorem protocolPreparationCoinLen_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = unary (protocolPreparationCoinWidths lam C).sum := by
  obtain ⟨widths,hWidths,hw⟩ := protocolPreparationCoinWidths_polytime
  refine ⟨StringTransducers.unpackTuple ∘ widths,StringTransducers.unpackTuple_polytime.comp hWidths,?_⟩
  intro lam C
  change StringTransducers.unpackTuple (widths (commonInput lam C)) = _
  rw [hw,StringTransducers.unpackTuple_tup]
  induction protocolPreparationCoinWidths lam C with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.sum_cons]
    exact (List.replicate_add i is.sum true).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRunTapeProgram


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Read one run's private order bit, the priority words, and the colors
from its fixed contiguous interval. -/
theorem preparationRunTapeFields_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ k ell bits (raw : Str),
      let n := k.copies ell
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [unary n,unary bits,raw]) =
        tup [[tape.order],List.ofFn tape.priorities,List.ofFn tape.colors] := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let m := argument (0 : Fin 2)
  obtain ⟨amount,hAmount,ha⟩ := mul m (add (mul (constant 2) m) (argument 1))
  let priorityLength (w : Str) := amount (tup [field 0 w,field 1 w])
  have hPriorityLength : PolyTimeComputable priorityLength := hAmount.comp ((hField 0).tup2 (hField 1))
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let tag (w : Str) := read (encNat 0 ++ (encNat 1 ++ field 2 w))
  have hTag : PolyTimeComputable tag :=
    hRead.comp ((StringTransducers.prepend_polytime (encNat 0 ++ encNat 1)).comp (hField 2))
  let priorities (w : Str) := read (encNat 1 ++ (close (priorityLength w) ++ field 2 w))
  have hPriorities : PolyTimeComputable priorities :=
    hRead.comp ((StringTransducers.prepend_polytime (encNat 1)).comp
      ((hClose.comp hPriorityLength).append (hField 2)))
  let colors (w : Str) := read (close (true :: priorityLength w) ++ (close (field 0 w) ++ field 2 w))
  have hColors : PolyTimeComputable colors :=
    hRead.comp ((hClose.comp ((StringTransducers.prepend_polytime [true]).comp hPriorityLength)).append
      ((hClose.comp (hField 0)).append (hField 2)))
  refine ⟨fun w => tup [tag w,priorities w,colors w],?_,?_⟩
  · apply tuple_polytime [tag,priorities,colors]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTag
    · exact hPriorities
    · exact hColors
  · intro k ell bits raw n tape
    let w := tup [unary n,unary bits,raw]
    let p := n*(2*n+bits)
    have h0 : field 0 w = unary n := hF 0 ![unary n,unary bits,raw]
    have h1 : field 1 w = unary bits := hF 1 ![unary n,unary bits,raw]
    have h2 : field 2 w = raw := hF 2 ![unary n,unary bits,raw]
    have hP : priorityLength w = unary p := by
      change amount (tup [field 0 w,field 1 w]) = _
      rw [h0,h1]
      exact ha ![n,bits]
    have hCloseEq (a : ℕ) : close (unary a) = encNat a := by simp [close,StringTransducers.rewriteBits,encNat,unary]
    have hTagEq : tag w = [tape.order] := by
      change read (encNat 0 ++ (encNat 1 ++ field 2 w)) = _
      rw [h2,hr]
      rfl
    have hPriorEq : priorities w = List.ofFn tape.priorities := by
      change read (encNat 1 ++ (close (priorityLength w) ++ field 2 w)) = _
      rw [hP,h2,hCloseEq,hr]
      rfl
    have hColorEq : colors w = List.ofFn tape.colors := by
      change read (close (true :: priorityLength w) ++ (close (field 0 w) ++ field 2 w)) = _
      rw [hP,h0,h2,show true :: unary p = unary (p+1) from List.replicate_succ.symm,hCloseEq,hCloseEq,hr]
      apply congrArg List.ofFn
      funext i
      change raw.getD ((p+1)+i.val) false = raw.getD ((1+p)+i.val) false
      rw [Nat.add_comm p 1]
    change tup [tag w,priorities w,colors w] = _
    rw [hTagEq,hPriorEq,hColorEq]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRunPlanProgram


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def runPlanHeader (v ell bits : ℕ) : Str :=
  tup [unary (7^v),unary bits,unary (4^ell),unary (14^ell)]

private theorem cvqcPrivate4_runDimensionWord_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v ell bits,
      f (runPlanHeader v ell bits) = MBQCDimensions.code (k.dimensions v) := by
  obtain ⟨geometry,hGeo,hg⟩ := oneRunGeometry_polytime
  obtain ⟨first,hFirst,hf⟩ := TupleFieldEmitter.extractField_polytime 0
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let constant := StringTransducers.rewriteBits k.code [] (fun _ => [])
  have hConstant : PolyTimeComputable constant := StringTransducers.rewriteBits_polytime ..
  let parameters (w : Str) := tup [tup [field 0 w,field 2 w,field 3 w],constant w]
  have hShort : PolyTimeComputable (fun w => tup [field 0 w,field 2 w,field 3 w]) := by
    apply tuple_polytime [field 0,field 2,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  refine ⟨first ∘ geometry ∘ parameters,hFirst.comp (hGeo.comp (hShort.tup2 hConstant)),?_⟩
  intro v ell bits
  let a : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  let w := runPlanHeader v ell bits
  have hGet (i : Fin 4) : field i w = a i := hF i a
  have hArgs : parameters w = tup [tup [unary (7^v),unary (4^ell),unary (14^ell)],k.code] := by
    change tup [tup [field 0 w,field 2 w,field 3 w],constant w] = _
    rw [hGet 0,hGet 2,hGet 3,show constant w = k.code by simp [constant,StringTransducers.rewriteBits]]
    rfl
  change first (geometry (parameters w)) = _
  rw [hArgs,hg,List.map_replicate]
  have hCopies : 0 < k.copies ell := Nat.mul_pos (by decide) (Nat.pow_pos (by cases k <;> decide))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hCopies.ne'
  rw [hn,List.replicate_succ]
  simpa only [tup,List.flatMap_cons,List.flatMap_nil,List.nil_append] using
    hf [] rfl (MBQCDimensions.code (k.dimensions v)) (tup (List.replicate n (MBQCDimensions.code (k.dimensions v))))

private theorem cvqcPrivate4_runLeafCount_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v ell bits,
      f (runPlanHeader v ell bits) = unary (k.realCopies ell) := by
  let i : Fin 4 := if k = .ccz then 3 else 2
  obtain ⟨field,hField,hf⟩ := tupField_polytime i
  refine ⟨field,hField,?_⟩
  intro v ell bits
  exact (hf ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]).trans (by cases k <;> rfl)

private theorem cvqcPrivate4_doubleUnary_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n, f (unary n) = unary (2*n) := by
  let double (w : Str) := id w ++ id w
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨double,hId.append hId,?_⟩
  intro n
  change unary n ++ unary n = unary (2*n)
  rw [Nat.two_mul]
  exact (List.replicate_add n n true).symm

/-- Build one private plan table from its order, priorities, and colors.
Every run of the roster uses the same provided permutation tape. -/
theorem preparationRunPlansFromWord_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ ell bits (raw : Str)
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [runPlanHeader v ell bits,List.ofFn πTape,raw]) =
        tup ((preparationRunPlans v π tape).map MBQCCopyPlan.encode) := by
  obtain ⟨geom,hGeom,hg⟩ := cvqcPrivate4_runDimensionWord_polytime k
  obtain ⟨leaf,hLeaf,hl⟩ := cvqcPrivate4_runLeafCount_polytime k
  obtain ⟨double,hDouble,hd⟩ := cvqcPrivate4_doubleUnary_polytime
  obtain ⟨slices,hSlices,hs⟩ := preparationRunTapeFields_polytime
  obtain ⟨angles,hAngles,ha⟩ := k.preparationAngleWord_polytime
  obtain ⟨plans,hPlans,hp⟩ := mbqcPrivateCopyPlansFromTape_polytime
  choose inputField hInput hIF using (fun i : Fin 3 => tupField_polytime i)
  choose head hHead hH using (fun i : Fin 4 => tupField_polytime i)
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  let header := inputField 0
  let headField (i : Fin 4) := head i ∘ header
  have hHeadField (i : Fin 4) : PolyTimeComputable (headField i) := (hHead i).comp (hInput 0)
  let leaves := leaf ∘ header
  have hLeaves : PolyTimeComputable leaves := hLeaf.comp (hInput 0)
  let count := double ∘ leaves
  have hCount : PolyTimeComputable count := hDouble.comp hLeaves
  let rows := pair 0 ∘ geom ∘ header
  let cols := pair 1 ∘ geom ∘ header
  have hRows : PolyTimeComputable rows := (hPair 0).comp (hGeom.comp (hInput 0))
  have hCols : PolyTimeComputable cols := (hPair 1).comp (hGeom.comp (hInput 0))
  let precision := headField 1
  let priorityWidth (w : Str) := double (count w) ++ precision w
  have hPriorityWidth : PolyTimeComputable priorityWidth := (hDouble.comp hCount).append (hHeadField 1)
  let expand := StringTransducers.rewriteBits [] [] (fun _ => unary 6)
  have hExpand : PolyTimeComputable expand := StringTransducers.rewriteBits_polytime ..
  let permWidth (w : Str) := expand (headField 0 w) ++ precision w
  have hPermWidth : PolyTimeComputable permWidth := (hExpand.comp (hHeadField 0)).append (hHeadField 1)
  let slicesInput (w : Str) := tup [count w,precision w,inputField 2 w]
  have hSlicesInput : PolyTimeComputable slicesInput := by
    apply tuple_polytime [count,precision,inputField 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCount
    · exact hHeadField 1
    · exact hInput 2
  let secret (i : Fin 3) := inputField i ∘ slices ∘ slicesInput
  have hSecret (i : Fin 3) : PolyTimeComputable (secret i) := (hInput i).comp (hSlices.comp hSlicesInput)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let permSeed (w : Str) := tup [inputField 1 w,empty w,permWidth w]
  have hPermSeed : PolyTimeComputable permSeed := by
    apply tuple_polytime [inputField 1,empty,permWidth]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hInput 1
    · exact hEmpty
    · exact hPermWidth
  let anglesWord (w : Str) := angles (tup [headField 0 w,secret 0 w,permSeed w])
  have hAnglesWord : PolyTimeComputable anglesWord := by
    apply hAngles.comp
    apply tuple_polytime [headField 0,secret 0,permSeed]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hHeadField 0
    · exact hSecret 0
    · exact hPermSeed
  refine ⟨fun w => plans (tup [count w,leaves w,priorityWidth w,rows w,cols w,anglesWord w,secret 1 w,secret 2 w]),
    ?_,?_⟩
  · apply hPlans.comp
    apply tuple_polytime [count,leaves,priorityWidth,rows,cols,anglesWord,secret 1,secret 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCount
    · exact hLeaves
    · exact hPriorityWidth
    · exact hRows
    · exact hCols
    · exact hAnglesWord
    · exact hSecret 1
    · exact hSecret 2
  · intro v hv ell bits raw πTape π tape
    let n := k.copies ell
    let hdw := runPlanHeader v ell bits
    let w := tup [hdw,List.ofFn πTape,raw]
    let a : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
    have hInputEq (i : Fin 3) : inputField i w = (![hdw,List.ofFn πTape,raw] : Fin 3 → Str) i :=
      hIF i ![hdw,List.ofFn πTape,raw]
    have hHeadEq (i : Fin 4) : headField i w = a i := by
      change head i (inputField 0 w) = _
      rw [show inputField 0 w = hdw from hInputEq 0]
      exact hH i a
    have hLeavesEq : leaves w = unary (k.realCopies ell) := by
      change leaf (inputField 0 w) = _
      rw [show inputField 0 w = hdw from hInputEq 0,hl]
    have hCountEq : count w = unary n := by
      change double (leaves w) = _
      rw [hLeavesEq,hd]
      rfl
    have hPriorityEq : priorityWidth w = unary (2*n+bits) := by
      change double (count w) ++ headField 1 w = _
      rw [hCountEq,hd,show headField 1 w = unary bits from hHeadEq 1]
      exact (List.replicate_add _ _ true).symm
    have hSecretEq (i : Fin 3) : secret i w = (![[tape.order],List.ofFn tape.priorities,List.ofFn tape.colors] : Fin 3 → Str) i := by
      change inputField i (slices (tup [count w,headField 1 w,inputField 2 w])) = _
      rw [hCountEq,show headField 1 w = unary bits from hHeadEq 1,show inputField 2 w = raw from hInputEq 2,hs k ell bits raw]
      exact hIF i ![[tape.order],List.ofFn tape.priorities,List.ofFn tape.colors]
    have hDim : geom (inputField 0 w) = MBQCDimensions.code (k.dimensions v) := by
      rw [show inputField 0 w = hdw from hInputEq 0,hg]
    have hRowEq : rows w = unary (k.dimensions v).1 := by
      change pair 0 (geom (inputField 0 w)) = _
      rw [hDim]
      exact hP 0 ![unary (k.dimensions v).1,unary (k.dimensions v).2]
    have hColEq : cols w = unary (k.dimensions v).2 := by
      change pair 1 (geom (inputField 0 w)) = _
      rw [hDim]
      exact hP 1 ![unary (k.dimensions v).1,unary (k.dimensions v).2]
    have hExpandEq (b : ℕ) : expand (unary b) = unary (6*b) := by
      rw [show 6*b = b*6 from Nat.mul_comm ..,show unary (b*6) = (List.replicate b (unary 6)).flatten
        from (List.flatten_replicate_replicate).symm]
      simp [expand,StringTransducers.rewriteBits,unary,List.flatMap_def]
    have hPermWidthEq : permWidth w = unary (2*(3*7^v)+bits) := by
      change expand (headField 0 w) ++ headField 1 w = _
      rw [show headField 0 w = unary (7^v) from hHeadEq 0,show headField 1 w = unary bits from hHeadEq 1,
        hExpandEq,show 6*7^v = 2*(3*7^v) by ring]
      exact (List.replicate_add _ _ true).symm
    let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
    have hAnglesEq : anglesWord w = mbqcAnglesWord real.angles := by
      change angles (tup [headField 0 w,secret 0 w,tup [inputField 1 w,empty w,permWidth w]]) = _
      rw [show headField 0 w = unary (7^v) from hHeadEq 0,show secret 0 w = [tape.order] from hSecretEq 0,
        show inputField 1 w = List.ofFn πTape from hInputEq 1,show empty w = unary 0 by simp [empty,StringTransducers.rewriteBits,unary],
        hPermWidthEq,ha v hv]
    have hGeo : (real.shape.rows,real.shape.columns) = k.dimensions v := (k.preparationCopyGeometry v π tape.order none).1
    have hR : (k.dimensions v).1 = real.shape.rows := congrArg Prod.fst hGeo.symm
    have hC : (k.dimensions v).2 = real.shape.columns := congrArg Prod.snd hGeo.symm
    change plans (tup [count w,leaves w,priorityWidth w,rows w,cols w,anglesWord w,secret 1 w,secret 2 w]) = _
    rw [hCountEq,hLeavesEq,hPriorityEq,hRowEq,hColEq,hAnglesEq,
      show secret 1 w = List.ofFn tape.priorities from hSecretEq 1,
      show secret 2 w = List.ofFn tape.colors from hSecretEq 2,hR,hC]
    exact hp n (k.realCopies ell) (2*n+bits) real.shape.rows real.shape.columns
      (by change k.realCopies ell ≤ 2*k.realCopies ell; omega)
      real.angles tape.priorities tape.colors

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRunPlanDispatch


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

private def cvqcPrivate5_kindIndex : PreparationTreeKind → Fin 5
  | .zero => 0
  | .plus => 1
  | .hadamard => 2
  | .cnotPair => 3
  | .ccz => 4

private def cvqcPrivate5_kindAt : Fin 5 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz]

private theorem cvqcPrivate5_kindAt_index (k : PreparationTreeKind) : cvqcPrivate5_kindAt (cvqcPrivate5_kindIndex k) = k := by cases k <;> rfl

private theorem cvqcPrivate5_kindIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ k : PreparationTreeKind, f k.code = unary (cvqcPrivate5_kindIndex k).val := by
  let advance (q : Fin 8) (b : Bool) : Fin 8 := ⟨(2*q.val+b.toNat)%8,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun w => unary (w.foldl advance 0).val,FiniteStateReadout.polytime advance (fun i => unary i.val) 0,?_⟩
  intro k
  cases k <;> rfl

/-- Select the actual run-plan compiler using its public preparation type.
The paired tape interval and shared permutation tape remain private. -/
theorem preparationRunPlanDispatch_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (k : PreparationTreeKind) v, 1 ≤ v → ∀ ell bits (raw : Str)
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],tup [k.code,raw]]) =
        tup ((preparationRunPlans v π tape).map MBQCCopyPlan.encode) := by
  obtain ⟨index,hIndex,hi⟩ := cvqcPrivate5_kindIndex_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  choose render hRender hs using (fun i : Fin 5 => preparationRunPlansFromWord_polytime (cvqcPrivate5_kindAt i))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let which := index ∘ field 0 ∘ field 1
  have hWhich : PolyTimeComputable which := hIndex.comp ((hField 0).comp (hField 1))
  let input (w : Str) := tup [field 0 (field 0 w),field 1 (field 0 w),field 1 (field 1 w)]
  have hInput : PolyTimeComputable input := by
    apply tuple_polytime [field 0 ∘ field 0,field 1 ∘ field 0,field 1 ∘ field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 1).comp (hField 0)
    · exact (hField 1).comp (hField 1)
  let choices (w : Str) := tup ((List.ofFn render).map fun f => f (input w))
  have hChoices : PolyTimeComputable choices := by
    have h := tuple_polytime ((List.ofFn render).map fun f => f ∘ input) (by
      intro g hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact (hRender i).comp hInput)
    simpa only [choices,List.map_map,Function.comp_def] using h
  refine ⟨fun w => pick (tup [which w,choices w]),hPick.comp (hWhich.tup2 hChoices),?_⟩
  intro k v hv ell bits raw πTape π tape
  let header := tup [runPlanHeader v ell bits,List.ofFn πTape]
  let tail := tup [k.code,raw]
  let w := tup [header,tail]
  have h0 : field 0 w = header := hF 0 ![header,tail]
  have h1 : field 1 w = tail := hF 1 ![header,tail]
  have hWhichEq : which w = unary (cvqcPrivate5_kindIndex k).val := by
    change index (field 0 (field 1 w)) = _
    rw [h1,show field 0 tail = k.code from hF 0 ![k.code,raw],hi]
  have hInputEq : input w = tup [runPlanHeader v ell bits,List.ofFn πTape,raw] := by
    change tup [field 0 (field 0 w),field 1 (field 0 w),field 1 (field 1 w)] = _
    rw [h0,h1,show field 0 header = runPlanHeader v ell bits from hF 0 ![runPlanHeader v ell bits,List.ofFn πTape],
      show field 1 header = List.ofFn πTape from hF 1 ![runPlanHeader v ell bits,List.ofFn πTape],
      show field 1 tail = raw from hF 1 ![k.code,raw]]
  let options := (List.ofFn render).map fun f => f (input w)
  change pick (tup [which w,tup options]) = _
  rw [hWhichEq,hp _ _ (by simp [options])]
  change ((List.ofFn render).map fun f => f (input w))[(cvqcPrivate5_kindIndex k).val] = _
  rw [List.getElem_map,List.getElem_ofFn,hInputEq,hs _ v hv ell bits raw πTape,cvqcPrivate5_kindAt_index]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRosterPlans


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

/-- All job intervals are processed in the public roster order. The
single code permutation is shared by every generated run. -/
noncomputable def preparationRosterPlans (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) : List MBQCCopyPlan :=
  (jobs.zip tapes).flatMap fun (k,w) => preparationRunPlans v π (preparationRunTapeFromWord k ell bits w)

theorem preparationRosterPlans_valid (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) :
    ∀ p ∈ preparationRosterPlans v ell bits π jobs tapes, p.Valid := by
  intro p hp
  obtain ⟨⟨k,w⟩,_,hp⟩ := List.mem_flatMap.mp hp
  exact preparationRunPlans_valid v π (preparationRunTapeFromWord k ell bits w) p hp

theorem preparationRosterPlans_geometry (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterPlans v ell bits π jobs tapes).map MBQCCopyPlan.dimensions =
      preparationGeometry v ell jobs := by
  induction jobs generalizing tapes with
  | nil => rfl
  | cons k jobs ih =>
    cases tapes with
    | nil => simp at hLen
    | cons w tapes =>
      have he : jobs.length = tapes.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hLen
      simp only [preparationRosterPlans,List.zip_cons_cons,List.flatMap_cons,List.map_append,preparationRunPlans_geometry,
        preparationGeometry]
      exact congrArg (List.replicate (k.copies ell) (k.dimensions v) ++ ·) (ih tapes he)

/-- Replay a polynomial-time row compiler on the matching public job and
private tape interval of each run, in the original roster order. -/
theorem preparationRosterRows_polytime {render : Str → Str} (hRender : PolyTimeComputable render) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (header : Str) (jobs : List PreparationTreeKind) (tapes : List Str),
      jobs.length = tapes.length →
      f (tup [header,preparationJobsCode jobs,tup tapes,unary jobs.length]) =
        (jobs.zip tapes).flatMap fun p => render (tup [header,tup [p.1.code,p.2]]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose inner hInner hI using (fun j : Fin 4 => tupField_polytime j)
  let field (j : Fin 4) := inner j ∘ outer 0
  have hField (j : Fin 4) : PolyTimeComputable (field j) := (hInner j).comp (hOuter 0)
  let record (i : Fin 4) (w : Str) := lookup (tup [outer 1 w,field i w])
  have hRecord (i : Fin 4) : PolyTimeComputable (record i) :=
    hLookup.comp ((hOuter 1).tup2 (hField i))
  let row (w : Str) := render (tup [field 0 w,tup [record 1 w,record 2 w]])
  have hRow : PolyTimeComputable row := hRender.comp ((hField 0).tup2 ((hRecord 1).tup2 (hRecord 2)))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,inner 3 w]),hLoop.comp (hIdent.tup2 (hInner 3)),?_⟩
  intro header jobs tapes hLen
  let a : Fin 4 → Str := ![header,preparationJobsCode jobs,tup tapes,unary jobs.length]
  let input := tup (List.ofFn a)
  let paired := jobs.zip tapes
  have hPairs : paired.length = jobs.length := by simp [paired,hLen]
  let result (p : PreparationTreeKind × Str) := render (tup [header,tup [p.1.code,p.2]])
  have hAt (i : ℕ) (hi : i < jobs.length) : row (tup [input,unary i]) = result (paired[i]'(by omega)) := by
    let w := tup [input,unary i]
    have h0 : outer 0 w = input := hO 0 ![input,unary i]
    have h1 : outer 1 w = unary i := hO 1 ![input,unary i]
    have hF (j : Fin 4) : field j w = a j := by
      change inner j (outer 0 w) = _
      rw [h0]
      exact hI j a
    have hKind : record 1 w = jobs[i].code := by
      change lookup (tup [outer 1 w,field 1 w]) = _
      rw [h1,show field 1 w = tup (jobs.map PreparationTreeKind.code) from hF 1,hl _ _ (by simpa using hi),List.getElem_map]
    have hRaw : record 2 w = tapes[i]'(by omega) := by
      change lookup (tup [outer 1 w,field 2 w]) = _
      rw [h1,show field 2 w = tup tapes from hF 2,hl _ _ (by omega)]
    have hPair : paired[i]'(by omega) = (jobs[i],tapes[i]'(by omega)) := by
      simp only [paired,List.getElem_zip]
    change render (tup [field 0 w,tup [record 1 w,record 2 w]]) = _
    rw [show field 0 w = header from hF 0,hKind,hRaw,hPair]
  change loop (tup [ident input,inner 3 input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],
    show inner 3 input = unary jobs.length from hI 3 a,h]
  have hRows : ((List.range jobs.length).map (fun i => row (tup [input,unary i]))) =
      paired.map result := by
    apply List.ext_getElem
    · simp [hPairs]
    · intro i hi hi'
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact hAt i (by simpa using hi)
  change ((List.range jobs.length).map (fun i => row (tup [input,unary i]))).flatten = _
  rw [hRows,List.flatMap_def]

/-- The verifier computes every private copy plan from the matching run
interval while passing the same permutation tape to each run compiler. -/
theorem preparationRosterPlans_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ ell bits
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))) (jobs : List PreparationTreeKind) (tapes : List Str),
      jobs.length = tapes.length →
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      f (tup [tup [runPlanHeader v ell bits,List.ofFn πTape],preparationJobsCode jobs,tup tapes,unary jobs.length]) =
        tup ((preparationRosterPlans v ell bits π jobs tapes).map MBQCCopyPlan.encode) := by
  obtain ⟨dispatch,hDispatch,hd⟩ := preparationRunPlanDispatch_polytime
  obtain ⟨f,hf,h⟩ := preparationRosterRows_polytime hDispatch
  refine ⟨f,hf,?_⟩
  intro v hv ell bits πTape jobs tapes hLen π
  rw [h _ _ _ hLen,List.flatMap_congr (fun p _ => hd p.1 v hv ell bits p.2 πTape)]
  let plan (p : PreparationTreeKind × Str) := preparationRunPlans v π (preparationRunTapeFromWord p.1 ell bits p.2)
  change (jobs.zip tapes).flatMap (fun p => tup ((plan p).map MBQCCopyPlan.encode)) =
    tup (((jobs.zip tapes).flatMap plan).map MBQCCopyPlan.encode)
  simp only [tup,List.map_flatMap,List.flatMap_map,List.flatMap_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCoinError


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- The actual tape precision absorbs a factor with quadratic exponent in
the security scale and any fixed multiplicative bound. This includes the
weighted approximation of the marked-source law. -/
theorem protocolCoinPrecision_weighted_error (A C : ℝ) (hC : 0 ≤ C) :
    ∃ threshold : ℕ, ∀ μ : ℕ, threshold ≤ μ →
      C * Real.exp (A*(μ : ℝ)^2) / (2 : ℝ)^protocolCoinPrecision μ ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨threshold,ht⟩ := cubic_decay_le_exp A C hC
  refine ⟨threshold,fun μ hμ => ?_⟩
  have hBits : (μ : ℝ)^3 ≤ (protocolCoinPrecision μ : ℝ) := by
    exact_mod_cast (Nat.le_succ (μ^3))
  have hLog : (1/16 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hDen : Real.exp ((μ : ℝ)^3/16) ≤ (2 : ℝ)^protocolCoinPrecision μ := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    exact mul_le_mul hBits (by simpa using hLog) (by norm_num) (Nat.cast_nonneg _)
  calc
    _ ≤ C * Real.exp (A*(μ : ℝ)^2) / Real.exp ((μ : ℝ)^3/16) :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_pos _) hDen
    _ = C * Real.exp (A*(μ : ℝ)^2 - (μ : ℝ)^3/16) := by rw [Real.exp_sub,mul_div_assoc]
    _ ≤ _ := ht μ hμ

end QSampVerif.HNTest.NativeMeasurement

end


