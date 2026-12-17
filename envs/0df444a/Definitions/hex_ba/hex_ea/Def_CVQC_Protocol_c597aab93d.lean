-- Prove2me | Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
-- name    : CVQC_Protocol_c597aab93d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:33:32.723376+00:00
-- url     : https://prove2.me/theorems/baea60cf-bd9a-5feb-9833-159054b95d05
-- title:
--   Source Parameters
-- statement:
--   - **Source Parameters.** Compute the source and preparation scale from the real common input.
--   - **Native Parameters.** The native thresholds, copy counts and authentication parameters in Section 14. The last two fields count leaves of the arity-four and arity-fourteen trees.
--   - **Preparation Jobs.** Every job is one independent cut-and-choose run feeding a particular distillation tree. The CNOT gadget uses the arity-two bare pair.
--   - **Preparation Circuits.** Keep the gadget's member, layer, track, and endpoint order when placing its logical wires.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolSourceParameters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSourceParameters.lean), [Lem_QSampVerif_ProtocolNativeParameters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeParameters.lean), [Lem_QSampVerif_ProtocolPreparationJobs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationJobs.lean), [Lem_QSampVerif_ProtocolPreparationCircuits](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationCircuits.lean), [Lem_QSampVerif_ProtocolPreparationGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationGeometry.lean), [Lem_QSampVerif_ProtocolPreparationBlocks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationBlocks.lean), [Lem_QSampVerif_ProtocolPrivateCopies](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPrivateCopies.lean), [Lem_QSampVerif_ProtocolPermutationSwitchPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPermutationSwitchPlacement.lean), [Lem_QSampVerif_ProtocolPreparationPrefixProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationPrefixProgram.lean), [Lem_QSampVerif_ProtocolPrivatePermutationProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPrivatePermutationProgram.lean), [Lem_QSampVerif_ProtocolPreparationReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparationReadout.lean), [Lem_QSampVerif_ProtocolSelectedResourceRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedResourceRecord.lean), [Lem_QSampVerif_ProtocolSelectedRunBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedRunBank.lean), [Lem_QSampVerif_ProtocolSelectedRosterBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedRosterBank.lean), [Lem_QSampVerif_ProtocolHonestOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestOutput.lean), [Lem_QSampVerif_ProtocolRetainedFourContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRetainedFourContinuation.lean), [Lem_QSampVerif_ProtocolPriorityCoinLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPriorityCoinLaw.lean), [Lem_QSampVerif_ProtocolPriorityTapeExactRanks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPriorityTapeExactRanks.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSourceParameters.lean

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

import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_35.hex_12.Def_CVQC_Compiler_ee39de7cc3
import Definitions.hex_1d.hex_69.Def_CVQC_QuantumCircuits_f7c50dca3e
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSourceParameters


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Compute the source and preparation scale from the real common input. -/
theorem protocolScale_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolScale lam C.encode.length) := by
  obtain ⟨clog,hClog,hc⟩ := TicketPrecisionEmitter.clogUnary_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let two := StringTransducers.rewriteBits (unary 2) [] (fun _ => [])
  let one := StringTransducers.rewriteBits (unary 1) [] (fun _ => [])
  have hTwo : PolyTimeComputable two := StringTransducers.rewriteBits_polytime ..
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let size (w : Str) := unary (field 1 w).length ++ two w
  have hSize : PolyTimeComputable size := (unaryLength_polytime.comp (hField 1)).append hTwo
  refine ⟨fun w => field 0 w ++ clog (size w) ++ one w,((hField 0).append (hClog.comp hSize)).append hOne,?_⟩
  intro lam C
  let w := commonInput lam C
  have h0 : field 0 w = unary lam := hF 0 ![unary lam,C.encode]
  have h1 : field 1 w = C.encode := hF 1 ![unary lam,C.encode]
  have hJoin (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
  have hSizeEq : size w = unary (C.encode.length+2) := by
    change unary (field 1 w).length ++ two w = _
    rw [h1,show two w = unary 2 by simp [two,StringTransducers.rewriteBits],hJoin]
  change field 0 w ++ clog (size w) ++ one w = _
  rw [h0,hSizeEq,hc,show one w = unary 1 by simp [one,StringTransducers.rewriteBits],hJoin,hJoin]
  rfl

private theorem cvqcPrivate1_protocolFixedPower_hasProgram {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (n : ℕ) :
    HasProgram (fun a => f a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant (k := k) 1
  | succ n ih => simpa only [pow_succ] using mul ih hf

namespace HNTest.NativeMeasurement

/-- The source's homomorphic circuit is fixed. Its actual depth suffices
for the public QFHE request. -/
noncomputable def protocolSourceDepth : ℕ := depth sourceCircuit.circ

theorem protocolSourceRequest_polytime (b : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = (sourceRequest ((protocolScale lam C.encode.length)^b) protocolSourceDepth).serialInput := by
  obtain ⟨scale,hScale,hs⟩ := protocolScale_polytime
  obtain ⟨power,hPower,hp⟩ := cvqcPrivate1_protocolFixedPower_hasProgram (argument (0 : Fin 1)) b
  let security := power ∘ selfDelim ∘ scale
  have hSecurity : PolyTimeComputable security := hPower.comp (StringTransducers.selfDelim_polytime.comp hScale)
  let appendRequest (w : Str) := tup [w,unary protocolSourceDepth,unary (Question.frameWidth 9),unary sourceCircuit.k,sourceCircuit.code]
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let constant (s : Str) := StringTransducers.rewriteBits s [] (fun _ => [])
  have hConstant (s : Str) : PolyTimeComputable (constant s) := StringTransducers.rewriteBits_polytime ..
  have hConstantApply (s w : Str) : constant s w = s := by
    induction w with
    | nil => simp [constant,StringTransducers.rewriteBits]
    | cons x w ih =>
      simp only [constant,StringTransducers.rewriteBits,List.flatMap_cons,List.nil_append] at ih ⊢
      exact ih
  have hPack (w : Str) : tup [identity w,constant (unary protocolSourceDepth) w,constant (unary (Question.frameWidth 9)) w,
      constant (unary sourceCircuit.k) w,constant sourceCircuit.code w] = appendRequest w := by
    rw [show identity w = w by simp [identity,StringTransducers.rewriteBits],hConstantApply,hConstantApply,hConstantApply,hConstantApply]
  have hAppend : PolyTimeComputable appendRequest := by
    have h := tuple_polytime [identity,constant (unary protocolSourceDepth),constant (unary (Question.frameWidth 9)),
      constant (unary sourceCircuit.k),constant sourceCircuit.code] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact hIdentity
      · apply hConstant
      · apply hConstant
      · apply hConstant
      · apply hConstant)
    simpa only [List.map_cons,List.map_nil,hPack] using h
  refine ⟨appendRequest ∘ security,hAppend.comp hSecurity,?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  have hκ : security (commonInput lam C) = unary (μ^b) := by
    change power (selfDelim (scale (commonInput lam C))) = _
    rw [hs lam C]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hp (fun _ : Fin 1 => μ)
  change appendRequest (security (commonInput lam C)) = _
  rw [hκ]
  rfl

/-- The public source machine resources are derived from the actual
common input and bound all coins, packets, and compiled evaluations of
the designated source circuit. -/
theorem protocolSourcePublicFamily {S : QFHEScheme} (hS : S.Efficient) (b : ℕ) :
    ∃ (family : ℕ → TargetCircuit → PublicSource) (f : Str → Str), PolyTimeComputable f ∧
      ∀ lam C,
        let μ := protocolScale lam C.encode.length
        let p := family lam C
        f (commonInput lam C) = p.serialInput ∧ p.circuit = sourceCircuit ∧
        SourcePacketsFit S (μ^b) protocolSourceDepth p.packetSize p.data p.gates p.reports := by
  obtain ⟨request,hRequest,hr⟩ := protocolSourceRequest_polytime b
  obtain ⟨family,hCircuit,⟨encode,hEncode,he⟩,hFit⟩ := schemeBounds_polytime hS
  refine ⟨fun lam C => family (sourceRequest ((protocolScale lam C.encode.length)^b) protocolSourceDepth),
    encode ∘ request,hEncode.comp hRequest,?_⟩
  intro lam C μ p
  let d := sourceRequest (μ^b) protocolSourceDepth
  have hCode : p.circuit = sourceCircuit := hCircuit d
  refine ⟨?_,hCode,?_⟩
  · change encode (request (commonInput lam C)) = _
    rw [hr]
    exact he d
  · intro x hLen g e
    exact hFit d (List.ofFn g) x (List.ofFn e) List.length_ofFn hLen.le List.length_ofFn

end HNTest.NativeMeasurement

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeParameters


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate2_ceilingLogUnary_polytime (base : ℕ) (hBase : 1 < base) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n : ℕ, f (unary n) = unary (Nat.clog base n) := by
  obtain ⟨raise,hRaise,hr⟩ := UnaryCeilingPower.polytime base 2 1 hBase (by decide) (by rw [pow_one]; omega)
  obtain ⟨logTwo,hLogTwo,hl⟩ := TicketPrecisionEmitter.clogUnary_polytime
  refine ⟨logTwo ∘ raise,hLogTwo.comp hRaise,?_⟩
  intro n
  change logTwo (raise (unary n)) = _
  rw [hr,hl,Nat.clog_pow 2 _ (by decide)]

/-- The native thresholds, copy counts and authentication parameters in
Section 14. The last two fields count leaves of the arity-four and
arity-fourteen trees. Their public copy counts are twice the leaf counts. -/
def protocolNativeParameterWord (μ : ℕ) : Str :=
  let d := 8*μ
  let h := μ^3
  let ell := Nat.clog 2 (h+2*d+1)
  let v := Nat.clog 3 h
  tup [unary d,unary (256*d),unary h,unary ell,unary v,unary (3^v),unary (7^v),unary (4^ell),unary (14^ell)]

/-- Compile the published depth and fixed-arity output counts without
running an exponential-size computation on the security-scale word. -/
theorem protocolNativeParameterWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ μ : ℕ, f (unary μ) = protocolNativeParameterWord μ := by
  let m := argument (0 : Fin 1)
  have hD : HasProgram (fun a : Fin 1 → ℕ => 8*a 0) := mul (constant 8) m
  have hH : HasProgram (fun a : Fin 1 → ℕ => (a 0)^3) := by
    simpa only [pow_succ,pow_zero,one_mul] using mul (mul m m) m
  obtain ⟨t,hTolerance,ht⟩ := mul (constant 256) hD
  obtain ⟨limit,hLimit,hlimit⟩ := add (add hH (mul (constant 2) hD)) (constant 1)
  obtain ⟨d,hDefect,hd⟩ := hD
  obtain ⟨h,hCutoff,hh⟩ := hH
  obtain ⟨binaryLog,hBinaryLog,hl⟩ := TicketPrecisionEmitter.clogUnary_polytime
  obtain ⟨ternaryLog,hTernaryLog,hv⟩ := cvqcPrivate2_ceilingLogUnary_polytime 3 (by decide)
  obtain ⟨distance,hDistance,hdist⟩ := UnaryCeilingPower.polytime 3 3 1 (by decide) (by decide) (by decide)
  obtain ⟨width,hWidth,hw⟩ := UnaryCeilingPower.polytime 3 7 2 (by decide) (by decide) (by decide)
  obtain ⟨four,hFour,hfour⟩ := UnaryCeilingPower.polytime 2 4 2 (by decide) (by decide) (by decide)
  obtain ⟨fourteen,hFourteen,hfourteen⟩ := UnaryCeilingPower.polytime 2 14 4 (by decide) (by decide) (by decide)
  let defect := d ∘ selfDelim
  let tolerance := t ∘ selfDelim
  let cutoff := h ∘ selfDelim
  let threshold := limit ∘ selfDelim
  have hFrame := StringTransducers.selfDelim_polytime
  have hM : PolyTimeComputable threshold := hLimit.comp hFrame
  have hB : PolyTimeComputable cutoff := hCutoff.comp hFrame
  let fields := [defect,tolerance,cutoff,binaryLog ∘ threshold,ternaryLog ∘ cutoff,distance ∘ cutoff,
    width ∘ cutoff,four ∘ threshold,fourteen ∘ threshold]
  have hf : PolyTimeComputable (fun w => tup (fields.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDefect.comp hFrame
    · exact hTolerance.comp hFrame
    · exact hB
    · exact hBinaryLog.comp hM
    · exact hTernaryLog.comp hB
    · exact hDistance.comp hB
    · exact hWidth.comp hB
    · exact hFour.comp hM
    · exact hFourteen.comp hM
  refine ⟨_,hf,?_⟩
  intro μ
  have hInput : input (fun _ : Fin 1 => μ) = selfDelim (unary μ) := by
    simp only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hDef : defect (unary μ) = unary (8*μ) := by
    change d (selfDelim (unary μ)) = _
    rw [← hInput]
    exact hd _
  have hTol : tolerance (unary μ) = unary (256*(8*μ)) := by
    change t (selfDelim (unary μ)) = _
    rw [← hInput]
    exact ht _
  have hCube : cutoff (unary μ) = unary (μ^3) := by
    change h (selfDelim (unary μ)) = _
    rw [← hInput]
    exact hh _
  have hCut : threshold (unary μ) = unary (μ^3+2*(8*μ)+1) := by
    change limit (selfDelim (unary μ)) = _
    rw [← hInput]
    exact hlimit _
  simp only [fields,List.map_cons,List.map_nil,Function.comp_apply,hDef,hTol,hCube,hCut,hl,hv,hdist,hw,hfour,hfourteen,
    protocolNativeParameterWord]

theorem protocolNativeParametersFromCommon_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = protocolNativeParameterWord (protocolScale lam C.encode.length) := by
  obtain ⟨scale,hScale,hs⟩ := protocolScale_polytime
  obtain ⟨params,hParams,hp⟩ := protocolNativeParameterWord_polytime
  refine ⟨params ∘ scale,hParams.comp hScale,?_⟩
  intro lam C
  change params (scale (commonInput lam C)) = _
  rw [hs,hp]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationJobs


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout UnaryTupleArithmetic

/-- Every job is one independent cut-and-choose run feeding a particular
distillation tree. The CNOT gadget uses the arity-two bare pair. -/
inductive PreparationTreeKind where
  | zero | plus | hadamard | cnotPair | ccz
  deriving DecidableEq

namespace PreparationTreeKind

def code : PreparationTreeKind → Str
  | .zero => [false,false,false]
  | .plus => [false,false,true]
  | .hadamard => [false,true,false]
  | .cnotPair => [false,true,true]
  | .ccz => [true,false,false]

def logicalWires : PreparationTreeKind → ℕ
  | .zero | .plus => 1
  | .hadamard => 2
  | .cnotPair => 16*2
  | .ccz => 3

def arity : PreparationTreeKind → ℕ
  | .ccz => 14
  | _ => 4

def realCopies (k : PreparationTreeKind) (depth : ℕ) : ℕ := k.arity^depth
def copies (k : PreparationTreeKind) (depth : ℕ) : ℕ := 2*k.realCopies depth

end PreparationTreeKind

def preparationJobsCode (word : List PreparationTreeKind) : Str := tup (word.map PreparationTreeKind.code)

private theorem cvqcPrivate3_preparationJobsCode_append (a b : List PreparationTreeKind) :
    preparationJobsCode (a++b) = preparationJobsCode a ++ preparationJobsCode b := by
  simp only [preparationJobsCode,List.map_append,tup,List.flatMap_append]

private theorem cvqcPrivate3_preparationJobsCode_replicate (n : ℕ) (w : List PreparationTreeKind) :
    preparationJobsCode (List.replicate n w).flatten = RepeatEmitter.repeatPayload n (preparationJobsCode w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,cvqcPrivate3_preparationJobsCode_append,ih,RepeatEmitter.repeatPayload]

/-- One root for the magic state and a fresh H pair, gadget pair, or lower
track root for each respective use in the physical CCZ injection. -/
def cczEvaluationJobs : List PreparationTreeKind :=
  [.ccz] ++ List.replicate 4 .hadamard ++ List.replicate 3 .cnotPair ++ List.replicate 6 .zero

/-- The auxiliary roots for one complete Section 10 distillation block.
The zeros include both the syndrome and the lower-track inputs. -/
def cczDistillationNodeJobs : List PreparationTreeKind :=
  List.replicate 138 .zero ++ List.replicate 24 .plus ++
    List.replicate 67 .hadamard ++ List.replicate 42 .cnotPair

/-- The internal vertices of a complete 14-ary distillation tree. -/
def cczDistillationNodes (depth : ℕ) : ℕ := (14^depth-1)/13

theorem cczDistillationNodes_succ (depth : ℕ) :
    cczDistillationNodes (depth+1) = 1+14*cczDistillationNodes depth := by
  have h (d : ℕ) : 14^d = 13*cczDistillationNodes d + 1 := by
    induction d with
    | zero => decide
    | succ d ih =>
      have hEq : 14^(d+1) = 13*(14*cczDistillationNodes d+1)+1 := by rw [pow_succ,ih]; ring
      have hDiv : cczDistillationNodes (d+1) = 14*cczDistillationNodes d+1 := by
        change (14^(d+1)-1)/13 = 14*cczDistillationNodes d+1
        rw [hEq,Nat.add_sub_cancel]
        omega
      rw [hDiv]
      exact hEq
  have hNext := h (depth+1)
  rw [pow_succ,h depth] at hNext
  omega

def gatePreparationJobs (nodes : ℕ) : Bool → List PreparationTreeKind
  | false => [.hadamard]
  | true => cczEvaluationJobs ++ (List.replicate nodes cczDistillationNodeJobs).flatten

/-- Initialization includes every realified work wire. Each instruction
then receives its own disjoint interval of jobs in the shared roster. -/
def preparationJobs (wireCount nodes : ℕ) (tags : Str) : List PreparationTreeKind :=
  List.replicate wireCount .zero ++ tags.flatMap (gatePreparationJobs nodes)

def protocolPreparationJobs (lam : ℕ) (C : TargetCircuit) : List PreparationTreeKind :=
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  preparationJobs (ambientWidth C.n (targetTicketBits lam C)) (cczDistillationNodes ell)
    ((compiledTargetWord lam C).map PhysicalEmitter.gateTag)

private theorem cvqcPrivate3_constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have hf : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← hf]
  exact StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate3_repeatFixed_polytime {p : Str → Str} (hp : PolyTimeComputable p) (s : Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ w n, p w = unary n → f w = RepeatEmitter.repeatPayload n s := by
  obtain ⟨repeatWord,hRepeat,hr⟩ := RepeatEmitter.repeatPayload_polytime
  let frame := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => repeatWord (frame (p w) ++ s),(hRepeat.comp ((hFrame.comp hp).append (cvqcPrivate3_constant_polytime s))),?_⟩
  intro w n hn
  have hEnc : frame (p w) = encNat n := by rw [hn]; simp [frame,encNat,unary,StringTransducers.rewriteBits]
  change repeatWord (frame (p w) ++ s) = _
  rw [hEnc,hr]

private theorem cvqcPrivate3_gatePreparationJobs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ nodes (b : Bool),
      f (input (![nodes,b.toNat] : Fin 2 → ℕ)) = preparationJobsCode (gatePreparationJobs nodes b) := by
  let bit := argument (1 : Fin 2)
  obtain ⟨hCount,hHCount,hh⟩ := sub (constant 1) bit
  obtain ⟨cCount,hCCount,hc⟩ := bit
  obtain ⟨auxCount,hAuxCount,ha⟩ := mul (argument (0 : Fin 2)) (argument 1)
  obtain ⟨hEmit,hH,heH⟩ := cvqcPrivate3_repeatFixed_polytime hHCount (preparationJobsCode [.hadamard])
  obtain ⟨cEmit,hC,heC⟩ := cvqcPrivate3_repeatFixed_polytime hCCount (preparationJobsCode cczEvaluationJobs)
  obtain ⟨auxEmit,hAux,heAux⟩ := cvqcPrivate3_repeatFixed_polytime hAuxCount (preparationJobsCode cczDistillationNodeJobs)
  refine ⟨fun w => hEmit w ++ (cEmit w ++ auxEmit w),hH.append (hC.append hAux),?_⟩
  intro nodes b
  let a : Fin 2 → ℕ := ![nodes,b.toNat]
  change hEmit (input a) ++ (cEmit (input a) ++ auxEmit (input a)) = _
  rw [heH _ _ (hh a),heC _ _ (hc a),heAux _ _ (ha a)]
  cases b
  · simp [a,gatePreparationJobs,RepeatEmitter.repeatPayload]
  · simp [a,gatePreparationJobs,cvqcPrivate3_preparationJobsCode_append,cvqcPrivate3_preparationJobsCode_replicate,RepeatEmitter.repeatPayload]

private theorem cvqcPrivate3_preparationJobs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ wireCount nodes tags, f (tup [unary wireCount,unary nodes,tags]) =
      preparationJobsCode (preparationJobs wireCount nodes tags) := by
  obtain ⟨emit,hEmit,he⟩ := cvqcPrivate3_gatePreparationJobs_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hEmit
  obtain ⟨distribute,hDistribute,hd⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun i : Fin 3 => HonestSourceEval.tupField_polytime i)
  obtain ⟨zeros,hZeros,hz⟩ := cvqcPrivate3_repeatFixed_polytime (hField 0) (preparationJobsCode [.zero])
  let frame := StringTransducers.rewriteBits [] [] (fun b => selfDelim (unary b.toNat))
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  let records (w : Str) := distribute (selfDelim (field 1 w) ++ frame (field 2 w))
  have hRecords : PolyTimeComputable records :=
    hDistribute.comp ((StringTransducers.selfDelim_polytime.comp (hField 1)).append (hFrame.comp (hField 2)))
  refine ⟨fun w => zeros w ++ map (records w),hZeros.append (hMap.comp hRecords),?_⟩
  intro wireCount nodes tags
  let w := tup [unary wireCount,unary nodes,tags]
  have hW : field 0 w = unary wireCount := hF 0 ![unary wireCount,unary nodes,tags]
  have hN : field 1 w = unary nodes := hF 1 ![unary wireCount,unary nodes,tags]
  have hT : field 2 w = tags := hF 2 ![unary wireCount,unary nodes,tags]
  change zeros w ++ map (distribute (selfDelim (field 1 w) ++ frame (field 2 w))) = _
  have hTagFrame : frame tags = tup (tags.map fun b => unary b.toNat) := by
    simp [frame,StringTransducers.rewriteBits,tup,List.flatMap_map]
  rw [hz _ _ hW,hN,hT,hTagFrame,hd,hm,List.flatMap_map]
  have hZerosEq : RepeatEmitter.repeatPayload wireCount (preparationJobsCode [.zero]) =
      preparationJobsCode (List.replicate wireCount .zero) := by
    rw [← cvqcPrivate3_preparationJobsCode_replicate]
    congr 1
    suffices ∀ n : ℕ, (List.replicate n [PreparationTreeKind.zero]).flatten = List.replicate n .zero from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.singleton_append,ih]
  rw [hZerosEq,preparationJobs,cvqcPrivate3_preparationJobsCode_append]
  congr 1
  clear hTagFrame hT hN hW w
  induction tags with
  | nil => rfl
  | cons b tags ih =>
    change emit (input (![nodes,b.toNat] : Fin 2 → ℕ)) ++
      List.flatMap (fun a => emit (tup [unary nodes,a])) (tags.map fun b => unary b.toNat) =
      preparationJobsCode (gatePreparationJobs nodes b ++ tags.flatMap (gatePreparationJobs nodes))
    rw [he,cvqcPrivate3_preparationJobsCode_append,ih]

/-- Allocate the complete public roster directly from the original
security parameter and target circuit. -/
theorem protocolPreparationJobs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = preparationJobsCode (protocolPreparationJobs lam C) := by
  obtain ⟨compiled,hCompiled,hc⟩ := compiledTargetCircuit_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨params,hParams,hp⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨leaf,hLeaf,hl⟩ := TupleFieldEmitter.extractField_polytime 8
  obtain ⟨nodes,hNodes,hn⟩ := UnaryVariableDivision.div (sub (argument (0 : Fin 1)) (constant 1)) (constant 13)
  obtain ⟨physical,hPhysical,hPhys⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨emit,hEmit,he⟩ := cvqcPrivate3_preparationJobs_polytime
  let wn := width ∘ compiled
  let nn := nodes ∘ selfDelim ∘ leaf ∘ params
  let tn := tags ∘ physical
  have hnP : PolyTimeComputable nn := hNodes.comp
    (StringTransducers.selfDelim_polytime.comp (hLeaf.comp hParams))
  refine ⟨fun w => emit (tup [wn w,nn w,tn w]),hEmit.comp (tuple_polytime [wn,nn,tn] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hWidth.comp hCompiled
    · exact hnP
    · exact hTags.comp hPhysical
  · intro lam C
    let μ := protocolScale lam C.encode.length
    let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let w := commonInput lam C
    have hWeq : wn w = unary (ambientWidth C.n (targetTicketBits lam C)) := by
      change width (compiled (commonInput lam C)) = _
      rw [hc]
      exact hw [] rfl (unary (ambientWidth C.n (targetTicketBits lam C))) _
    have hLeq : leaf (params w) = unary (14^ell) := by
      change leaf (params (commonInput lam C)) = _
      rw [hp]
      let before := [unary (8*μ),unary (256*(8*μ)),unary (μ^3),unary ell,unary (Nat.clog 3 (μ^3)),
        unary (3 ^ Nat.clog 3 (μ^3)),unary (7 ^ Nat.clog 3 (μ^3)),unary (4^ell)]
      have hFrame : protocolNativeParameterWord μ = tup before ++ selfDelim (unary (14^ell)) ++ [] := by
        simp [protocolNativeParameterWord,before,ell,tup,List.append_assoc]
      rw [hFrame]
      exact hl before rfl _ []
    have hNeq : nn w = unary (cczDistillationNodes ell) := by
      change nodes (selfDelim (leaf (params w))) = _
      rw [hLeq]
      simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        cczDistillationNodes] using hn (fun _ : Fin 1 => 14^ell)
    have hTeq : tn w = (compiledTargetWord lam C).map PhysicalEmitter.gateTag := by
      change tags (physical (commonInput lam C)) = _
      rw [hPhys,ht]
    change emit (tup [wn w,nn w,tn w]) = _
    rw [hWeq,hNeq,hTeq,he]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationCircuits


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity Distillation

private def cvqcPrivate4_boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def cvqcPrivate4_pairIndex {A B : Type} {m n : ℕ} (e : A ≃ Fin m) (f : B ≃ Fin n) :
    A × B ≃ Fin (m*n) := (e.prodCongr f).trans finProdFinEquiv

private def cvqcPrivate4_cnotGadgetSlots : GadgetSlot 2 ≃ Fin 16 :=
  cvqcPrivate4_pairIndex cvqcPrivate4_boolIndex (cvqcPrivate4_pairIndex cvqcPrivate4_boolIndex (cvqcPrivate4_pairIndex cvqcPrivate4_boolIndex (Equiv.refl (Fin 2))))

/-- Keep the gadget's member, layer, track, and endpoint order when placing
its logical wires. -/
def cnotGadgetEndpoints : GadgetEndpoint 2 ≃ Fin (16*2) :=
  cvqcPrivate4_pairIndex cvqcPrivate4_cnotGadgetSlots (Equiv.refl (Fin 2))

/-- Slot order used by the fixed logical preparation circuit. -/
def cnotGadgetSlotOrder : Fin 16 ≃ GadgetSlot 2 := cvqcPrivate4_cnotGadgetSlots.symm

def cnotGadgetPairWire (order : Bool) (s : GadgetSlot 2) : Fin 2 ↪ Fin (16*2) :=
  (⟨fun i => (s,i),fun _ _ h => congrArg Prod.snd h⟩ : Fin 2 ↪ GadgetEndpoint 2).trans
    ((gadgetEndpointLayout order).trans cnotGadgetEndpoints).toEmbedding

private def cvqcPrivate4_cnotGadgetSeedWord (order : Bool) : List (Instr (16*2)) :=
  (List.ofFn fun i : Fin 16 =>
    let s := cvqcPrivate4_cnotGadgetSlots.symm i
    let e := (gadgetEndpointLayout order).trans cnotGadgetEndpoints
    let a := e (s,0)
    let b := e (s,1)
    let h : a ≠ b := by
      intro he
      have hBit := congrArg Prod.snd (e.injective he)
      exact (by decide : (0 : Fin 2) ≠ 1) hBit
    [Instr.h a,Instr.cnot a b h]).flatten

private theorem cvqcPrivate4_cnotGadgetSeedWord_length (order : Bool) : (cvqcPrivate4_cnotGadgetSeedWord order).length = 32 := by
  cases order <;> rfl

/-- The logical preparation starts on computational zeros. CNOT gadget
leaves are prepared in their bare order and decorated after distillation.
CCZ leaves use the injection convention of Section 10. -/
def logicalWord : (k : PreparationTreeKind) → Bool → List (Instr k.logicalWires)
  | .zero,_ => []
  | .plus,_ => ([.h 0] : List (Instr 1))
  | .hadamard,_ => ([.h 0,.cnot 0 1 (by decide),.h 1] : List (Instr 2))
  | .cnotPair,order => cvqcPrivate4_cnotGadgetSeedWord order
  | .ccz,_ => ([.h 0,.h 1,.h 2] ++ nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide)) ++ [.h 2]

theorem logicalWord_cnotPair (order : Bool) :
    PreparationTreeKind.cnotPair.logicalWord order = (List.finRange 16).flatMap fun i =>
      (Steane.embedCircuit (cnotGadgetPairWire order (cnotGadgetSlotOrder i))
        [[Instr.h 0,Instr.cnot 0 1 (by decide)]]).flatten := by
  change (List.ofFn _).flatten = _
  rw [List.ofFn_eq_map,List.flatMap_def]
  rfl

def logicalWordSize : PreparationTreeKind → ℕ
  | .zero => 0
  | .plus => 1
  | .hadamard => 3
  | .cnotPair => 32
  | .ccz => 39

theorem logicalWord_length (k : PreparationTreeKind) (order : Bool) :
    (k.logicalWord order).length = k.logicalWordSize := by
  cases k
  · rfl
  · rfl
  · rfl
  · exact cvqcPrivate4_cnotGadgetSeedWord_length order
  · change (([Instr.h 0,Instr.h 1,Instr.h 2] ++ nativeCCZWord (n := 3) 0 1 2
        (by decide) (by decide) (by decide)) ++ [Instr.h 2]).length = 39
    rw [List.length_append,List.length_append,nativeCCZWord_length]
    rfl

/-- One common spare wire stays in the plus state between neighboring
controlled permuters. The following two spare rows belong to brickwork. -/
def physicalWires (k : PreparationTreeKind) (v : ℕ) : ℕ := k.logicalWires*(3*7^v)+1

def physicalBlock (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (3*7^v) ↪ Fin (k.physicalWires v) :=
  (⟨fun i => finProdFinEquiv (j,i),fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩ :
    Fin (3*7^v) ↪ Fin (k.logicalWires*(3*7^v))).trans (Fin.castLEEmb (by simp [physicalWires]))

private def cvqcPrivate4_firstPart (v : ℕ) : Fin (7^v) ↪ Fin (3*7^v) :=
  Fin.castLEEmb (by omega)

private def cvqcPrivate4_initialPart (v : ℕ) : Fin (2*7^v) ↪ Fin (3*7^v) :=
  Fin.castLEEmb (by omega)

def logicalInput (k : PreparationTreeKind) (v : ℕ) : Fin k.logicalWires ↪ Fin (k.physicalWires v) where
  toFun j := k.physicalBlock v j (cvqcPrivate4_firstPart v (Steane.encoderInput v))
  inj' := by
    intro i j h
    have hRows := congrArg (fun a : Fin (k.physicalWires v) => a.val) h
    change (finProdFinEquiv (i,cvqcPrivate4_firstPart v (Steane.encoderInput v))).val =
      (finProdFinEquiv (j,cvqcPrivate4_firstPart v (Steane.encoderInput v))).val at hRows
    exact congrArg Prod.fst (finProdFinEquiv.injective (Fin.ext hRows))

/-- Embed a resource block together with the common last control wire. -/
def blockWithControl (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (3*7^v+1) ↪ Fin (k.physicalWires v) where
  toFun i := if h : i.val < 3*7^v then k.physicalBlock v j ⟨i.val,h⟩ else (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))
  inj' := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    change (if ha : a.val < 3*7^v then k.physicalBlock v j ⟨a.val,ha⟩ else (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))) =
      (if hb : b.val < 3*7^v then k.physicalBlock v j ⟨b.val,hb⟩ else (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))) at h
    have hBound (i : Fin (3*7^v)) : (k.physicalBlock v j i).val < k.logicalWires*(3*7^v) :=
      (finProdFinEquiv (j,i)).isLt
    by_cases hA : a.val < 3*7^v <;> by_cases hB : b.val < 3*7^v
    · rw [dif_pos hA,dif_pos hB] at h
      exact Fin.ext (congrArg (fun i : Fin (3*7^v) => i.val) ((k.physicalBlock v j).injective h))
    · rw [dif_pos hA,dif_neg hB] at h
      have hLt := hBound ⟨a.val,hA⟩
      rw [h] at hLt
      exact (Nat.lt_irrefl _ hLt).elim
    · rw [dif_neg hA,dif_pos hB] at h
      have hLt := hBound ⟨b.val,hB⟩
      rw [← h] at hLt
      exact (Nat.lt_irrefl _ hLt).elim
    · exact Fin.ext (by omega)

/-- Change the data and zero-trap inputs from plus states to zeros. -/
def inputReset (k : PreparationTreeKind) (v : ℕ) : List (Instr (k.physicalWires v)) :=
  (List.ofFn fun j : Fin k.logicalWires =>
    List.ofFn fun i : Fin (2*7^v) => Instr.h (k.physicalBlock v j (cvqcPrivate4_initialPart v i))).flatten

/-- Apply the concatenated code encoder to the data part of every block. -/
def dataEncoding (k : PreparationTreeKind) (v : ℕ) : List (Instr (k.physicalWires v)) :=
  (List.ofFn fun j : Fin k.logicalWires =>
    (Steane.embedCircuit ((cvqcPrivate4_firstPart v).trans (k.physicalBlock v j)) (Steane.encoder v)).flatten).flatten

/-- The copies of the same private permutation network on every resource block. -/
def privatePermutation (k : PreparationTreeKind) (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) : List (Option (Instr (k.physicalWires v))) :=
  (List.ofFn fun j : Fin k.logicalWires =>
    (fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (blockWithControl k v j)))).flatten

/-- The complete real preparation word. Every wire starts in the plus state.
The same within-block permutation is embedded in every logical block. -/
def preparationSlots (k : PreparationTreeKind) (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) : List (Option (Instr (k.physicalWires v))) :=
  (inputReset k v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++
    dataEncoding k v).map some ++ privatePermutation k v π

private theorem cvqcPrivate4_flatten_ofFn_length {A : Type*} {n : ℕ} (f : Fin n → List A) (w : ℕ)
    (h : ∀ i, (f i).length = w) : (List.ofFn f).flatten.length = n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih (fun i => f i.succ) (fun i => h i.succ)]
    rw [Nat.succ_mul,Nat.add_comm]

theorem fixedAdjacentPositions_count (n : ℕ) : (fixedAdjacentPositions n).length = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fixedAdjacentPositions,List.length_append,List.length_map,List.length_range,ih,
      Nat.choose_succ_succ,Nat.choose_one_right]
    exact Nat.add_comm ..

def preparationSlotCount (k : PreparationTreeKind) (v : ℕ) : ℕ :=
  k.logicalWires*(2*7^v) + k.logicalWordSize + k.logicalWires*(3*(7^v-1)) +
    k.logicalWires*((3*7^v).choose 2*49)

theorem preparationSlots_length (k : PreparationTreeKind) (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) :
    (k.preparationSlots v π order).length = k.preparationSlotCount v := by
  have hReset : (inputReset k v).length = k.logicalWires*(2*7^v) :=
    cvqcPrivate4_flatten_ofFn_length _ _ (by intro i; simp)
  have hEncode : (dataEncoding k v).length = k.logicalWires*(3*(7^v-1)) := by
    apply cvqcPrivate4_flatten_ofFn_length
    intro j
    rw [List.length_flatten]
    change numInstr (Steane.embedCircuit _ (Steane.encoder v)) = _
    rw [show numInstr (Steane.embedCircuit ((cvqcPrivate4_firstPart v).trans (k.physicalBlock v j)) (Steane.encoder v)) =
      numInstr (Steane.encoder v) by simp [numInstr,Steane.embedCircuit,List.map_map,Function.comp_def]]
    rw [Steane.encoder_numInstr,Steane.encoder_length]
  have hPerm : (privatePermutation k v π).length = k.logicalWires*((3*7^v).choose 2*49) := by
    apply cvqcPrivate4_flatten_ofFn_length
    intro j
    rw [List.length_map,fixedSecretPermutationSlots_length,fixedAdjacentPositions_count]
  simp only [preparationSlots,List.length_append,List.length_map,hReset,logicalWord_length,hEncode,hPerm,
    preparationSlotCount]

def dimensions (k : PreparationTreeKind) (v : ℕ) : ℕ × ℕ :=
  (k.physicalWires v+2,8*(k.preparationSlotCount v*brickworkGateSlotStrips (k.physicalWires v))+1)

theorem preparationCopyGeometry (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (order : Bool) (color : Option Bool) :
    let copy := fixedGateSlotCopyPlan (k.preparationSlots v π order) color
    (copy.shape.rows,copy.shape.columns) = k.dimensions v ∧ copy.Valid := by
  exact ⟨by simp only [fixedGateSlotCopyPlan,preparationSlots_length,dimensions], fixedGateSlotCopyPlan_valid (k.preparationSlots v π order) color⟩

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationGeometry


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Decode the three-bit tree kind into its logical wire count, seed gate
count, and arity-fourteen indicator. -/
def preparationKindData (k : PreparationTreeKind) : Fin 3 → ℕ :=
  ![k.logicalWires,k.logicalWordSize,if k = .ccz then 1 else 0]

theorem preparationKindData_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k : PreparationTreeKind, f k.code = input (preparationKindData k) := by
  let advance (q : Fin 8) (b : Bool) : Fin 8 := ⟨(2*q.val+b.toNat)%8,Nat.mod_lt _ (by decide)⟩
  let kinds : Fin 8 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz,.zero,.zero,.zero]
  refine ⟨fun w => input (preparationKindData (kinds (w.foldl advance 0))),
    FiniteStateReadout.polytime advance (input ∘ preparationKindData ∘ kinds) 0,?_⟩
  intro k
  cases k <;> rfl

private def cvqcPrivate5_protocolGeometryArguments (b a c : ℕ) (k : PreparationTreeKind) : Fin 6 → ℕ :=
  ![b,a,c,k.logicalWires,k.logicalWordSize,if k = .ccz then 1 else 0]

private def cvqcPrivate5_physicalCount (a : Fin 6 → ℕ) : ℕ := a 3*(3*a 0)+1

private def cvqcPrivate5_slotsCount (a : Fin 6 → ℕ) : ℕ :=
  a 3*(2*a 0)+a 4+a 3*(3*(a 0-1))+a 3*((3*a 0).choose 2*49)

private def cvqcPrivate5_geometryData (a : Fin 6 → ℕ) : Fin 3 → ℕ :=
  ![2*(if a 5 = 0 then a 1 else a 2),cvqcPrivate5_physicalCount a+2,
    8*(cvqcPrivate5_slotsCount a*brickworkGateSlotStrips (cvqcPrivate5_physicalCount a))+1]

private theorem cvqcPrivate5_geometryData_program (i : Fin 3) : HasProgram (fun a => cvqcPrivate5_geometryData a i) := by
  let b := argument (0 : Fin 6)
  let q := argument (3 : Fin 6)
  let hBlock := mul (constant 3) b
  have hPhysical : HasProgram cvqcPrivate5_physicalCount := add (mul q hBlock) (constant 1)
  have hChoose : HasProgram (fun a : Fin 6 → ℕ => (3*a 0).choose 2) := by
    simpa only [Nat.choose_two_right] using
      UnaryVariableDivision.div (mul hBlock (sub hBlock (constant 1))) (constant 2)
  have hSlots : HasProgram cvqcPrivate5_slotsCount :=
    add (add (add (mul q (mul (constant 2) b)) (argument 4))
      (mul q (mul (constant 3) (sub b (constant 1))))) (mul q (mul hChoose (constant 49)))
  have hStrips : HasProgram (fun a => brickworkGateSlotStrips (cvqcPrivate5_physicalCount a)) :=
    mul (constant 6) (add (mul (constant 12) (add hPhysical (constant 2))) (constant 1))
  fin_cases i
  · have hEq : (fun a : Fin 6 → ℕ => 2*(if 0 < a 5 then a 2 else a 1)) =
        (fun a => cvqcPrivate5_geometryData a 0) := by
      funext a
      by_cases he : a 5 = 0
      · simp [cvqcPrivate5_geometryData,he]
      · have hPos : 0 < a 5 := Nat.pos_of_ne_zero he
        simp [cvqcPrivate5_geometryData,he,hPos]
    change HasProgram (fun a => cvqcPrivate5_geometryData a 0)
    rw [← hEq]
    exact mul (constant 2) (ifLt (constant 0) (argument 5) (argument 2) (argument 1))
  · exact add hPhysical (constant 2)
  · exact add (mul (constant 8) (mul hSlots hStrips)) (constant 1)

/-- Flatten the public dimensions of every copy in every distinct run. -/
def preparationGeometry (v ell : ℕ) (jobs : List PreparationTreeKind) : List MBQCDimensions :=
  jobs.flatMap fun k => List.replicate (k.copies ell) (k.dimensions v)

/-- Emit the equal public dimensions of all copies in one resource run. -/
theorem oneRunGeometry_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v ell (k : PreparationTreeKind),
      f (tup [tup [unary (7^v),unary (4^ell),unary (14^ell)],k.code]) =
        tup ((List.replicate (k.copies ell) (k.dimensions v)).map MBQCDimensions.code) := by
  obtain ⟨info,hInfo,hi⟩ := preparationKindData_polytime
  obtain ⟨geometry,hGeometry,hg⟩ := repack_polytime (fun i a => cvqcPrivate5_geometryData a i) cvqcPrivate5_geometryData_program
  obtain ⟨repeatWord,hRepeat,hr⟩ := RepeatEmitter.repeatPayload_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  let data (w : Str) := pair 0 w ++ info (pair 1 w)
  have hData : PolyTimeComputable data := (hPair 0).append (hInfo.comp (hPair 1))
  let request (w : Str) := geometry (data w)
  have hRequest : PolyTimeComputable request := hGeometry.comp hData
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let dimensions (w : Str) := tup [field 1 (request w),field 2 (request w)]
  have hDim : PolyTimeComputable dimensions := ((hField 1).comp hRequest).tup2 ((hField 2).comp hRequest)
  refine ⟨fun w => repeatWord (close (field 0 (request w)) ++ selfDelim (dimensions w)),
    hRepeat.comp ((hClose.comp ((hField 0).comp hRequest)).append (StringTransducers.selfDelim_polytime.comp hDim)),?_⟩
  intro v ell k
  let header := tup [unary (7^v),unary (4^ell),unary (14^ell)]
  let w := tup [header,k.code]
  have hArgs : data w = input (cvqcPrivate5_protocolGeometryArguments (7^v) (4^ell) (14^ell) k) := by
    change pair 0 w ++ info (pair 1 w) = _
    have h0 : pair 0 w = header := hP 0 ![header,k.code]
    have h1 : pair 1 w = k.code := hP 1 ![header,k.code]
    rw [h0,h1,hi]
    simp only [header,input,preparationKindData,cvqcPrivate5_protocolGeometryArguments,List.ofFn_succ,List.ofFn_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  have hComputed : request w = tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2] := by
    change geometry (data w) = _
    rw [hArgs,hg]
    cases k <;> rfl
  have hCount : field 0 (request w) = unary (k.copies ell) := by
    rw [hComputed]
    exact hF 0 ![unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]
  have hDimensions : dimensions w = (MBQCDimensions.code (k.dimensions v)) := by
    unfold dimensions
    rw [hComputed]
    have h1 := hF 1 ![unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]
    have h2 := hF 2 ![unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]
    change tup [field 1 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]),
      field 2 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2])] =
      tup [unary (k.dimensions v).1,unary (k.dimensions v).2]
    change field 1 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]) =
      unary (k.dimensions v).1 at h1
    change field 2 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]) =
      unary (k.dimensions v).2 at h2
    rw [h1,h2]
  change repeatWord (close (field 0 (request w)) ++ selfDelim (dimensions w)) = _
  rw [hCount,hDimensions]
  rw [show close (unary (k.copies ell)) = encNat (k.copies ell) by
    simp [close,StringTransducers.rewriteBits,encNat,unary],hr]
  simp only [RepeatEmitter.repeatPayload,tup,List.map_replicate,List.flatMap]

private theorem cvqcPrivate5_preparationGeometry_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v ell jobs,
      f (selfDelim (tup [unary (7^v),unary (4^ell),unary (14^ell)]) ++ preparationJobsCode jobs) =
        tup ((preparationGeometry v ell jobs).map MBQCDimensions.code) := by
  obtain ⟨raw,hRaw,hr⟩ := oneRunGeometry_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hRaw
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  refine ⟨map ∘ join,hMap.comp hJoin,?_⟩
  intro v ell jobs
  change map (join (selfDelim _ ++ tup (jobs.map PreparationTreeKind.code))) = _
  rw [hj,hm,List.flatMap_map,List.flatMap_map]
  induction jobs with
  | nil => rfl
  | cons k jobs ih =>
    rw [List.flatMap_cons,hr,ih]
    change tup ((List.replicate (k.copies ell) (k.dimensions v)).map MBQCDimensions.code) ++
      tup ((preparationGeometry v ell jobs).map MBQCDimensions.code) =
      tup (((List.replicate (k.copies ell) (k.dimensions v)) ++ preparationGeometry v ell jobs).map
        MBQCDimensions.code)
    simp only [List.map_append,tup,List.flatMap_append]

/-- The public list of copy graphs for the literal target-preparation
circuits and the exact number of copies of every tree's arity. -/
def protocolPreparationGeometry (lam : ℕ) (C : TargetCircuit) : List MBQCDimensions :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  preparationGeometry v ell (protocolPreparationJobs lam C)

theorem protocolPreparationGeometry_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) := by
  obtain ⟨params,hParams,hp⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨geo,hGeo,hg⟩ := cvqcPrivate5_preparationGeometry_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 6
  obtain ⟨four,hFour,h4⟩ := TupleFieldEmitter.extractField_polytime 7
  obtain ⟨fourteen,hFourteen,h14⟩ := TupleFieldEmitter.extractField_polytime 8
  let header (w : Str) := tup [width (params w),four (params w),fourteen (params w)]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [width ∘ params,four ∘ params,fourteen ∘ params]
    intro g h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hWidth.comp hParams
    · exact hFour.comp hParams
    · exact hFourteen.comp hParams
  refine ⟨fun w => geo (selfDelim (header w) ++ jobs w),
    hGeo.comp ((StringTransducers.selfDelim_polytime.comp hHeader).append hJobs),?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let w := commonInput lam C
  let preceding := [unary (8*μ),unary (256*(8*μ)),unary (μ^3),unary ell,unary v,unary (3^v)]
  let bw := unary (7^v)
  let b4 := unary (4^ell)
  let b14 := unary (14^ell)
  have hParam : params w = tup (preceding ++ [bw,b4,b14]) := by
    change params (commonInput lam C) = _
    rw [hp]
    rfl
  have hWidthEq : width (params w) = bw := by
    rw [hParam]
    have hShape : tup (preceding ++ [bw,b4,b14]) = tup preceding ++ selfDelim bw ++ tup [b4,b14] := by
      simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rw [hShape]
    exact hw preceding rfl bw (tup [b4,b14])
  have hFourEq : four (params w) = b4 := by
    rw [hParam]
    have hShape : tup (preceding ++ [bw,b4,b14]) = tup (preceding ++ [bw]) ++ selfDelim b4 ++ tup [b14] := by
      simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.flatMap_nil,List.nil_append]
    rw [hShape]
    exact h4 (preceding ++ [bw]) rfl b4 (tup [b14])
  have hFourteenEq : fourteen (params w) = b14 := by
    rw [hParam]
    have hShape : tup (preceding ++ [bw,b4,b14]) = tup (preceding ++ [bw,b4]) ++ selfDelim b14 ++ [] := by
      simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.flatMap_nil,List.append_nil]
    rw [hShape]
    exact h14 (preceding ++ [bw,b4]) rfl b14 []
  have hHeaderEq : header w = tup [unary (7^v),unary (4^ell),unary (14^ell)] := by
    change tup [width (params w),four (params w),fourteen (params w)] = tup [bw,b4,b14]
    rw [hWidthEq,hFourEq,hFourteenEq]
  change geo (selfDelim (header w) ++ jobs w) = _
  have hJob : jobs w = preparationJobsCode (protocolPreparationJobs lam C) := hj lam C
  rw [hHeaderEq,hJob,hg]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationBlocks


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

private def cvqcPrivate6_blockPrefix (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (factor : ℕ)
    (hf : factor ≤ 3) : Fin (factor*7^v) ↪ Fin (k.physicalWires v) :=
  (Fin.castLEEmb (Nat.mul_le_mul_right _ hf)).trans (k.physicalBlock v j)

private theorem cvqcPrivate6_blockPrefix_val (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (factor : ℕ)
    (hf : factor ≤ 3) (i : Fin (factor*7^v)) :
    (cvqcPrivate6_blockPrefix k v j factor hf i).val = j.val*(3*7^v)+i.val := by
  change i.val + (3*7^v)*j.val = j.val*(3*7^v)+i.val
  ac_rfl

/-- List the addressed data or reset rows of one resource block directly
from the unary code width and its position in the logical resource. -/
theorem blockPrefixWireList_polytime (k : PreparationTreeKind) (factor : ℕ) (hf : factor ≤ 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (j : Fin k.logicalWires),
      f (tup [unary (7^v),unary j.val]) = wireList (List.ofFn (cvqcPrivate6_blockPrefix k v j factor hf)) := by
  let D := ℕ × Fin k.logicalWires
  let args (d : D) : Fin 2 → ℕ := ![7^d.1,d.2.val]
  let count (a : Fin 2 → ℕ) : ℕ := factor*a 0
  let wires (d : D) : Fin (count (args d)) ↪ Fin (k.physicalWires d.1) := cvqcPrivate6_blockPrefix k d.1 d.2 factor hf
  let value (a : Fin 3 → ℕ) : ℕ := a 1*(3*a 0)+a 2
  have hCount : HasProgram count := mul (constant factor) (argument 0)
  have hValue : HasProgram value := add (mul (argument 1) (mul (constant 3) (argument 0))) (argument 2)
  obtain ⟨f,hfP,hs⟩ := NativeDynamicWireList.wireList_polytime args hCount wires value hValue (by
    intro d i
    exact (cvqcPrivate6_blockPrefix_val k d.1 d.2 factor hf i).symm)
  refine ⟨f,hfP,fun v j => ?_⟩
  exact hs (v,j)

private def cvqcPrivate6_dataBlock (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (7^v) ↪ Fin (k.physicalWires v) :=
  (Fin.castLEEmb (by omega)).trans (k.physicalBlock v j)

/-- Run the same data encoder at each of the disjoint data blocks.
The jobs retain the original increasing logical-wire order. -/
def dataEncodingJobs (k : PreparationTreeKind) (v : ℕ) : List (CircuitTemplate (k.physicalWires v)) :=
  List.ofFn fun j => ⟨7^v,cvqcPrivate6_dataBlock k v j,Steane.encoder v⟩

theorem dataEncodingJobs_word (k : PreparationTreeKind) (v : ℕ) :
    (k.dataEncodingJobs v).flatMap (fun j => j.instantiated.flatten) = k.dataEncoding v := by
  simp only [dataEncodingJobs,dataEncoding,List.flatMap,List.map_ofFn,Function.comp_def]
  rfl

private def cvqcPrivate6_blockWireBanks (k : PreparationTreeKind) (v factor : ℕ) (hf : factor ≤ 3) : List Str :=
  List.ofFn fun j : Fin k.logicalWires => wireList (List.ofFn (cvqcPrivate6_blockPrefix k v j factor hf))

private theorem cvqcPrivate6_blockWireBanks_polytime (k : PreparationTreeKind) (factor : ℕ) (hf : factor ≤ 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v,
      f (unary (7^v)) = tup (cvqcPrivate6_blockWireBanks k v factor hf) := by
  obtain ⟨block,hBlock,hb⟩ := blockPrefixWireList_polytime k factor hf
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime
    (StringTransducers.selfDelim_polytime.comp hBlock)
  let count := StringTransducers.rewriteBits (unary k.logicalWires) [] (fun _ => [])
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,count w]),hLoop.comp (hIdent.tup2 hCount),?_⟩
  intro v
  change loop (tup [ident (unary (7^v)),count (unary (7^v))]) = _
  rw [show ident (unary (7^v)) = unary (7^v) by simp [ident,StringTransducers.rewriteBits],
    show count (unary (7^v)) = unary k.logicalWires by simp [count,StringTransducers.rewriteBits],hl,
    ← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange k.logicalWires).flatMap
    (fun j => selfDelim (block (tup [unary (7^v),unary j.val]))) = _
  rw [List.flatMap_congr (fun j _ => congrArg selfDelim (hb v j))]
  simp only [tup,cvqcPrivate6_blockWireBanks,List.ofFn_eq_map,List.flatMap_map]

private theorem cvqcPrivate6_dataBlock_wireList (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    wireList (List.ofFn (cvqcPrivate6_blockPrefix k v j 1 (by decide))) = wireList (List.ofFn (cvqcPrivate6_dataBlock k v j)) := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn]
    rfl

private theorem cvqcPrivate6_packCircuitJobs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (code : Str) (wires : List Str),
      f (tup [code,tup wires]) = tup (wires.map fun w => tup [w,code]) := by
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let order (w : Str) := selfDelim (tup [field 1 w,field 0 w])
  have hOrder : PolyTimeComputable order :=
    StringTransducers.selfDelim_polytime.comp ((hField 1).tup2 (hField 0))
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hOrder
  refine ⟨fun w => map (join (selfDelim (field 0 w) ++ field 1 w)),
    hMap.comp (hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))),?_⟩
  intro code wires
  let w := tup [code,tup wires]
  change map (join (selfDelim (field 0 w) ++ field 1 w)) = _
  rw [show field 0 w = code from hF 0 ![code,tup wires],
    show field 1 w = tup wires from hF 1 ![code,tup wires],hj,hm,List.flatMap_map]
  have hAt (p : Str) : order (tup [code,p]) = selfDelim (tup [p,code]) := by
    change selfDelim (tup [field 1 (tup [code,p]),field 0 (tup [code,p])]) = _
    rw [show field 1 (tup [code,p]) = p from hF 1 ![code,p],
      show field 0 (tup [code,p]) = code from hF 0 ![code,p]]
  simp only [tup,List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  exact hAt p

private theorem cvqcPrivate6_dataEncodingJobs_input (k : PreparationTreeKind) (v : ℕ) :
    (k.cvqcPrivate6_blockWireBanks v 1 (by decide)).map (fun w => tup [w,encCirc (Steane.encoder v)]) =
      (k.dataEncodingJobs v).map CircuitTemplate.input := by
  rw [cvqcPrivate6_blockWireBanks,dataEncodingJobs,List.map_ofFn,List.map_ofFn]
  apply congrArg (List.ofFn (n := k.logicalWires))
  funext j
  change tup [wireList (List.ofFn (cvqcPrivate6_blockPrefix k v j 1 (by decide))),encCirc (Steane.encoder v)] =
    tup [wireList (List.ofFn (cvqcPrivate6_dataBlock k v j)),encCirc (Steane.encoder v)]
  rw [cvqcPrivate6_dataBlock_wireList]

/-- Compile the concrete Steane jobs from a unary block-width word. -/
theorem dataEncodingJobs_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v →
      f (unary (7^v)) = tup ((k.dataEncodingJobs v).map CircuitTemplate.input) := by
  obtain ⟨wires,hWires,hw⟩ := cvqcPrivate6_blockWireBanks_polytime k 1 (by decide)
  obtain ⟨encoder,hEncoder,he⟩ := Steane.encoder_polytime
  obtain ⟨field,hField,hF⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨pack,hPack,hp⟩ := cvqcPrivate6_packCircuitJobs_polytime
  let code := field ∘ encoder
  have hCode : PolyTimeComputable code := hField.comp hEncoder
  refine ⟨fun w => pack (tup [code w,wires w]),hPack.comp (hCode.tup2 hWires),?_⟩
  intro v hv
  let c := encCirc (Steane.encoder v)
  have hCodeEq : code (unary (7^v)) = c := by
    change field (encoder (unary (7^v))) = _
    rw [he v hv]
    exact hF ![unary (Steane.encoderInput v).val,c]
  change pack (tup [code (unary (7^v)),wires (unary (7^v))]) = _
  rw [hCodeEq,hw,hp]
  exact congrArg tup (cvqcPrivate6_dataEncodingJobs_input k v)

theorem dataEncodingCode_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v →
      f (unary (7^v)) = encCirc ((k.dataEncoding v).map (fun g => [g])) := by
  obtain ⟨jobs,hJobs,hj⟩ := dataEncodingJobs_polytime k
  obtain ⟨run,hRun,hr⟩ := instantiateCircuitTemplates_polytime
  refine ⟨run ∘ jobs,hRun.comp hJobs,?_⟩
  intro v hv
  change run (jobs (unary (7^v))) = _
  rw [hj v hv,hr]
  change encCirc (((k.dataEncodingJobs v).map CircuitTemplate.instantiated).flatten.flatten.map fun g => [g]) = _
  have hFlat : ((k.dataEncodingJobs v).map CircuitTemplate.instantiated).flatten.flatten =
      (k.dataEncodingJobs v).flatMap (fun j => j.instantiated.flatten) := by
    induction k.dataEncodingJobs v with
    | nil => rfl
    | cons j js ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.flatMap_cons,ih]
  rw [hFlat,dataEncodingJobs_word]

/-- Compile the initial Hadamards for just the data and zero-trap rows. -/
theorem inputResetCode_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v,
      f (unary (7^v)) = encCirc ((k.inputReset v).map (fun g => [g])) := by
  obtain ⟨blocks,hBlocks,hb⟩ := cvqcPrivate6_blockWireBanks_polytime k 2 (by decide)
  obtain ⟨emit,hEmit,he⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.h 0]]
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  obtain ⟨concat,hConcat,hc⟩ := StackMachineComposition.TupleMap.map_polytime hIdent
  refine ⟨emit ∘ concat ∘ blocks,hEmit.comp (hConcat.comp hBlocks),?_⟩
  intro v
  let addresses := (List.ofFn fun j : Fin k.logicalWires => List.ofFn (cvqcPrivate6_blockPrefix k v j 2 (by decide))).flatten
  have hAddress : concat (blocks (unary (7^v))) = wireList addresses := by
    rw [hb,hc]
    change (List.ofFn fun j : Fin k.logicalWires => wireList (List.ofFn (cvqcPrivate6_blockPrefix k v j 2 (by decide)))).flatMap ident =
      wireList addresses
    have hId (w : Str) : ident w = w := by simp [ident,StringTransducers.rewriteBits]
    simp only [addresses]
    have hList {n : ℕ} (xs : List (List (Fin n))) : wireList xs.flatten = xs.flatMap wireList := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [wireList,List.flatten_cons,List.map_append,tup,List.flatMap_append,List.flatMap_cons] at *
        rw [ih]
    rw [hList,List.ofFn_eq_map,List.flatMap_map,List.ofFn_eq_map,List.flatMap_map]
    simp only [hId]
  change emit (concat (blocks (unary (7^v)))) = _
  rw [hAddress,he,NativeUnaryGateSerialization.h_family]
  have hEq : addresses.map Instr.h = k.inputReset v := by
    simp only [addresses,inputReset,List.map_flatten,List.map_ofFn,Function.comp_def]
    congr 2
  rw [hEq]
  change encCirc (((k.inputReset v).map (fun g => [g])).flatten.map fun g => [g]) = _
  rw [show ((k.inputReset v).map (fun g => [g])).flatten = k.inputReset v by
    simpa only [List.flatMap_map,List.flatMap] using List.flatMap_singleton' (k.inputReset v)]

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPrivateCopies


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest

/-- Private tape for one run. The order bit is shared across its copies
and the color tape is independent of the positions selected as traps. -/
structure PreparationRunTape (k : PreparationTreeKind) (ell precision : ℕ) where
  order : Bool
  priorities : Qubits (k.copies ell * (2*k.copies ell+precision))
  colors : Qubits (k.copies ell)

noncomputable def PreparationRunTape.trapMask {k : PreparationTreeKind} {ell bits : ℕ}
    (tape : PreparationRunTape k ell bits) : FixedSelection (k.copies ell) (k.realCopies ell) :=
  permutationSelection (by unfold PreparationTreeKind.copies; omega)
    (priorityOrder (priorityTapeEquiv _ _ tape.priorities))

/-- Convert the private gate recipe and the tape to the real/trap copies
in their original physical order. -/
noncomputable def preparationRunPlans {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) : List MBQCCopyPlan :=
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  mbqcPrivateCopyPlans real.shape.rows real.shape.columns real.angles tape.trapMask.val tape.colors

theorem preparationRunPlans_geometry {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    (preparationRunPlans v π tape).map MBQCCopyPlan.dimensions =
      List.replicate (k.copies ell) (k.dimensions v) := by
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  change (mbqcPrivateCopyPlans real.shape.rows real.shape.columns real.angles tape.trapMask.val tape.colors).map
    (fun p => (p.shape.rows,p.shape.columns)) = _
  rw [mbqcPrivateCopyPlans_geometry,(k.preparationCopyGeometry v π tape.order none).1]

theorem preparationRunPlans_valid {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    ∀ p ∈ preparationRunPlans v π tape, p.Valid := by
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  have hp : real.angles.length = real.shape.rows*real.shape.columns :=
    (k.preparationCopyGeometry v π tape.order none).2 rfl
  exact mbqcPrivateCopyPlans_valid _ _ _ _ _ hp

/-- One tape per roster entry. Using an indexed tape keeps the colors and
order of distinct trees separate even for identical resource types. -/
inductive PreparationRosterTape (ell precision : ℕ) : List PreparationTreeKind → Type
  | nil : PreparationRosterTape ell precision []
  | cons {k : PreparationTreeKind} {ks : List PreparationTreeKind}
      (tape : PreparationRunTape k ell precision) (tail : PreparationRosterTape ell precision ks) :
      PreparationRosterTape ell precision (k::ks)

noncomputable def PreparationRosterTape.plans {ell bits : ℕ} (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) :
    {ks : List PreparationTreeKind} → PreparationRosterTape ell bits ks → List MBQCCopyPlan
  | _,.nil => []
  | _,.cons t ts => preparationRunPlans v π t ++ ts.plans v π

theorem PreparationRosterTape.plans_geometry {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) {ks : List PreparationTreeKind} (tape : PreparationRosterTape ell bits ks) :
    (tape.plans v π).map MBQCCopyPlan.dimensions = preparationGeometry v ell ks := by
  induction tape with
  | nil => rfl
  | cons t tail ih =>
    rw [PreparationRosterTape.plans,List.map_append,preparationRunPlans_geometry,ih]
    rfl

theorem PreparationRosterTape.plans_valid {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) {ks : List PreparationTreeKind} (tape : PreparationRosterTape ell bits ks) :
    ∀ p ∈ tape.plans v π, p.Valid := by
  induction tape with
  | nil => simp [PreparationRosterTape.plans]
  | cons t tail ih =>
    intro p hp
    change p ∈ preparationRunPlans v π t ++ tail.plans v π at hp
    exact (List.mem_append.mp hp).elim (preparationRunPlans_valid v π t p) (ih p)

private theorem cvqcPrivate7_selectionCount_word (n : ℕ) (w : Qubits n) :
    selectionCount n w = ((List.ofFn w).filter id).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectionCount,List.ofFn_succ,List.filter_cons,ih (Fin.tail w)]
    cases w 0 <;> simp [Nat.add_comm] <;> rfl

theorem preparationRunPlans_realPositions {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    (mbqcRealPositions (preparationRunPlans v π tape)).length = k.realCopies ell := by
  let n := k.copies ell
  let trap : Qubits n := tape.trapMask.val
  let p := preparationRunPlans v π tape
  have hLen : p.length = n := List.length_ofFn
  have hMask : mbqcRealMask p = List.ofFn (fun i => !(trap i)) := by
    change (List.ofFn _).map (fun q : MBQCCopyPlan => q.choice.isReal) = _
    rw [List.map_ofFn]
    congr 1
    funext i
    change (mbqcPrivateCopyPlan _ _ _ (trap i) (tape.colors i)).choice.isReal = !(trap i)
    cases trap i <;> rfl
  have hRange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  have hAt (i : Fin n) : (List.ofFn (fun j => !(trap j))).getD i.val false = !(trap i) := by
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have hReal : (mbqcRealPositions p).length = ((List.ofFn trap).filter (!·)).length := by
    unfold mbqcRealPositions
    rw [hLen,hRange,hMask,List.filter_map,List.length_map]
    simp only [Function.comp_def,hAt]
    simp only [List.ofFn_eq_map,List.filter_map,List.length_map,Function.comp_def]
  have hTrap : ((List.ofFn trap).filter id).length = k.realCopies ell :=
    (cvqcPrivate7_selectionCount_word n trap).symm.trans tape.trapMask.property
  have hSum := List.length_eq_length_filter_add (l := List.ofFn trap) id
  change (List.ofFn trap).length = ((List.ofFn trap).filter id).length + ((List.ofFn trap).filter (!·)).length at hSum
  rw [List.length_ofFn,hTrap,← hReal] at hSum
  change 2*k.realCopies ell = _ at hSum
  exact Nat.add_left_cancel (by simpa only [Nat.two_mul] using hSum.symm)

/-- Once the terminal pad conversions are complete, the reveal contains
every real copy because each run supplies exactly its tree's leaf count. -/
theorem preparationRunPlans_revealsEveryReal {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    let p := preparationRunPlans v π tape
    mbqcRunReveal (k.realCopies ell) p = tup [mbqcRealMask p,tup ((mbqcRealPositions p).map unary)] := by
  intro p
  rw [mbqcRunReveal,List.take_of_length_le (preparationRunPlans_realPositions v π tape).le]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPermutationSwitchPlacement


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def cvqcPrivate8_switchWires {n : ℕ} (upper : ℕ) (h : upper+1 < n) : Fin 3 ↪ Fin (n+1) where
  toFun := ![⟨upper,by omega⟩,⟨upper+1,by omega⟩,Fin.last n]
  inj' := by
    intro a b he
    have hv := congrArg (fun i : Fin (n+1) => i.val) he
    fin_cases a <;> fin_cases b
    · rfl
    · change upper = upper+1 at hv; omega
    · change upper = n at hv; omega
    · change upper+1 = upper at hv; omega
    · rfl
    · change upper+1 = n at hv; omega
    · change n = upper at hv; omega
    · change n = upper+1 at hv; omega
    · rfl

private def cvqcPrivate8_placedSwitchWires (k : PreparationTreeKind) (v : ℕ) (block : Fin k.logicalWires)
    (upper : ℕ) (h : upper+1 < 3*7^v) : Fin 3 ↪ Fin (k.physicalWires v) :=
  (cvqcPrivate8_switchWires upper h).trans (k.blockWithControl v block)

private theorem cvqcPrivate8_placedSwitchWires_values (k : PreparationTreeKind) (v : ℕ) (block : Fin k.logicalWires)
    (upper : ℕ) (h : upper+1 < 3*7^v) :
    (fun i : Fin 3 => (cvqcPrivate8_placedSwitchWires k v block upper h i).val) =
      ![block.val*(3*7^v)+upper,block.val*(3*7^v)+upper+1,k.logicalWires*(3*7^v)] := by
  have hBlock (q : ℕ) (hq : q < 3*7^v) :
      (k.blockWithControl v block ⟨q,by omega⟩).val = block.val*(3*7^v)+q := by
    change (if hp : q < 3*7^v then k.physicalBlock v block ⟨q,hp⟩ else
      (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))).val = _
    rw [dif_pos hq]
    change q+(3*7^v)*block.val = _
    ac_rfl
  have hLast : (k.blockWithControl v block (Fin.last (3*7^v))).val = k.logicalWires*(3*7^v) := by
    change (if hp : 3*7^v < 3*7^v then k.physicalBlock v block ⟨3*7^v,hp⟩ else
      (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))).val = _
    rw [dif_neg (Nat.lt_irrefl _)]
  funext i
  fin_cases i
  · exact hBlock upper (by omega)
  · exact hBlock (upper+1) h
  · exact hLast

private theorem cvqcPrivate8_switchPlacedSlots_eq (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (s : ℕ × Bool) (h : s.1+1 < 3*7^v) :
    (expandPermutationSwitch s h).map (Option.map (Steane.embedInstr (k.blockWithControl v j))) =
      (threeWireSwap s.2).map (Option.map (Steane.embedInstr (cvqcPrivate8_placedSwitchWires k v j s.1 h))) := by
  have hSmall : expandPermutationSwitch s h =
      (threeWireSwap s.2).map (Option.map (Steane.embedInstr (cvqcPrivate8_switchWires s.1 h))) := by
    exact (threeWireSwap_embed (cvqcPrivate8_switchWires s.1 h) s.2).symm
  rw [hSmall,List.map_map]
  apply List.map_congr_left
  intro g _
  cases g with
  | none => rfl
  | some g => cases g <;> rfl

/-- Compile one enabled or disabled neighboring switch on the actual
addresses of a specified resource block. -/
theorem placedSwitchSlots_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (j : Fin k.logicalWires) (s : ℕ × Bool) (h : s.1+1 < 3*7^v),
        f (tup [tup [unary (7^v),unary j.val],neighboringSwitchCode s]) =
          tup (((expandPermutationSwitch s h).map (Option.map (Steane.embedInstr (k.blockWithControl v j)))).map
            brickworkGateSlotCode) := by
  obtain ⟨switch,hSwitch,hs⟩ := brickworkSecretSwapSlots_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let b := argument (0 : Fin 3)
  let j := argument (1 : Fin 3)
  let row := argument (2 : Fin 3)
  let blockSize := mul (constant 3) b
  let base := mul j blockSize
  obtain ⟨upper,hUpper,hu⟩ := add base row
  obtain ⟨lower,hLower,hl⟩ := add (add base row) (constant 1)
  obtain ⟨control,hControl,hc⟩ := mul (constant k.logicalWires) blockSize
  let numbers (w : Str) := tup [field 0 (field 0 w),field 1 (field 0 w),field 0 (field 1 w)]
  have hNumbers : PolyTimeComputable numbers := by
    apply tuple_polytime [field 0 ∘ field 0,field 1 ∘ field 0,field 0 ∘ field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 1).comp (hField 0)
    · exact (hField 0).comp (hField 1)
  let physical (w : Str) := tup [upper (numbers w),lower (numbers w),control (numbers w)]
  have hPhysical : PolyTimeComputable physical := by
    apply tuple_polytime [upper ∘ numbers,lower ∘ numbers,control ∘ numbers]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hUpper.comp hNumbers
    · exact hLower.comp hNumbers
    · exact hControl.comp hNumbers
  let flag := field 1 ∘ field 1
  have hFlag : PolyTimeComputable flag := (hField 1).comp (hField 1)
  refine ⟨fun w => switch (tup [physical w,flag w]),hSwitch.comp (hPhysical.tup2 hFlag),?_⟩
  intro v j s h
  let a := tup [unary (7^v),unary j.val]
  let sCode := neighboringSwitchCode s
  let w := tup [a,sCode]
  have hFirst : field 0 w = a := hF 0 ![a,sCode]
  have hSecond : field 1 w = sCode := hF 1 ![a,sCode]
  have hData : numbers w = input (![7^v,j.val,s.1] : Fin 3 → ℕ) := by
    change tup [field 0 (field 0 w),field 1 (field 0 w),field 0 (field 1 w)] = _
    rw [hFirst,hSecond,show field 0 a = unary (7^v) from hF 0 ![unary (7^v),unary j.val],
      show field 1 a = unary j.val from hF 1 ![unary (7^v),unary j.val],
      show field 0 sCode = unary s.1 from hF 0 ![unary s.1,[s.2]]]
    rfl
  let e := cvqcPrivate8_placedSwitchWires k v j s.1 h
  have hPhys : physical w = tup (List.ofFn fun i => unary (e i).val) := by
    change tup [upper (numbers w),lower (numbers w),control (numbers w)] = _
    rw [hData,hu,hl,hc]
    have hAddr := cvqcPrivate8_placedSwitchWires_values k v j s.1 h
    change (fun i => (e i).val) = _ at hAddr
    rw [show (fun i => unary (e i).val) =
      (fun i => unary ((![j.val*(3*7^v)+s.1,j.val*(3*7^v)+s.1+1,k.logicalWires*(3*7^v)] : Fin 3 → ℕ) i))
      from congrArg (fun g : Fin 3 → ℕ => fun i => unary (g i)) hAddr]
    rfl
  have hFlagEq : flag w = [s.2] := by
    change field 1 (field 1 w) = _
    rw [hSecond]
    exact hF 1 ![unary s.1,[s.2]]
  change switch (tup [physical w,flag w]) = _
  rw [hPhys,hFlagEq,hs,← threeWireSwap_embed e s.2]
  rw [cvqcPrivate8_switchPlacedSlots_eq k v j s h]
  rfl

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationPrefixProgram


set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

private theorem cvqcPrivate9_logicalInputWires_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v,
      f (tup [unary (7^v),unary (Steane.encoderInput v).val]) = wireList (List.ofFn (k.logicalInput v)) := by
  let args (v : ℕ) : Fin 2 → ℕ := ![7^v,(Steane.encoderInput v).val]
  let value (a : Fin 3 → ℕ) : ℕ := a 2*(3*a 0)+a 1
  have hValue : HasProgram value := add (mul (argument 2) (mul (constant 3) (argument 0))) (argument 1)
  obtain ⟨f,hf,hs⟩ := NativeDynamicWireList.wireList_polytime args (constant k.logicalWires) k.logicalInput value hValue
    (by
      intro v i
      change i.val*(3*7^v) + (Steane.encoderInput v).val =
        (Steane.encoderInput v).val + (3*7^v)*i.val
      ac_rfl)
  exact ⟨f,hf,hs⟩

/-- Place the fixed logical resource word into the input wires of the
actual concatenated encoders. A bare gadget uses its private order bit. -/
theorem logicalPreparationCode_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ order : Bool,
      f (tup [unary (7^v),[order]]) =
        encCirc (((k.logicalWord order).map (Steane.embedInstr (k.logicalInput v))).map (fun g => [g])) := by
  obtain ⟨wire,hWire,hw⟩ := cvqcPrivate9_logicalInputWires_polytime k
  obtain ⟨encoder,hEncoder,he⟩ := Steane.encoder_polytime
  obtain ⟨remap,hRemap,hr⟩ := remapCircuit_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,hs⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let choices := [encCirc [k.logicalWord false],encCirc [k.logicalWord true]]
  let templates := StringTransducers.rewriteBits (tup choices) [] (fun _ => [])
  have hTemplate : PolyTimeComputable templates := StringTransducers.rewriteBits_polytime ..
  let code (w : Str) := pick (tup [select (field 1 w),templates w])
  have hCode : PolyTimeComputable code := hPick.comp ((hSelect.comp (hField 1)).tup2 hTemplate)
  let layout (w : Str) := wire (tup [field 0 w,field 0 (encoder (field 0 w))])
  have hLayout : PolyTimeComputable layout :=
    hWire.comp ((hField 0).tup2 ((hField 0).comp (hEncoder.comp (hField 0))))
  refine ⟨fun w => remap (tup [layout w,code w]),hRemap.comp (hLayout.tup2 hCode),?_⟩
  intro v hv order
  let w := tup [unary (7^v),[order]]
  have hWidth : field 0 w = unary (7^v) := hF 0 ![unary (7^v),[order]]
  have hOrder : field 1 w = [order] := hF 1 ![unary (7^v),[order]]
  have hInput : field 0 (encoder (unary (7^v))) = unary (Steane.encoderInput v).val := by
    rw [he v hv]
    exact hF 0 ![unary (Steane.encoderInput v).val,encCirc (Steane.encoder v)]
  have hLayoutEq : layout w = wireList (List.ofFn (k.logicalInput v)) := by
    change wire (tup [field 0 w,field 0 (encoder (field 0 w))]) = _
    rw [hWidth,hInput,hw]
  have hCodeEq : code w = encCirc [k.logicalWord order] := by
    change pick (tup [select (field 1 w),templates w]) = _
    rw [hOrder,hs [order] (by simp)]
    have hT : templates w = tup choices := by simp [templates,StringTransducers.rewriteBits]
    rw [hT]
    cases order
    · exact hp choices 0 (by simp [choices])
    · exact hp choices 1 (by simp [choices])
  change remap (tup [layout w,code w]) = _
  rw [hLayoutEq,hCodeEq,hr]
  simp [singletonLayers,Steane.embedCircuit]

/-- The gates before the common within-block permutation initialize the
resource and prepare it in the actual data and trap coordinates. -/
def unpermutedPreparationWord (k : PreparationTreeKind) (v : ℕ) (order : Bool) : List (Instr (k.physicalWires v)) :=
  k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++ k.dataEncoding v

theorem unpermutedPreparationSlots_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ order : Bool,
      f (tup [unary (7^v),[order]]) =
        tup ((k.unpermutedPreparationWord v order).map (brickworkGateSlotCode ∘ some)) := by
  obtain ⟨reset,hReset,hr⟩ := inputResetCode_polytime k
  obtain ⟨seed,hSeed,hs⟩ := logicalPreparationCode_polytime k
  obtain ⟨dataWord,hData,hd⟩ := dataEncodingCode_polytime k
  obtain ⟨slots,hSlots,ht⟩ := brickworkNativeSlots_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => slots (reset (field 0 w)) ++ slots (seed w) ++ slots (dataWord (field 0 w)),
    (((hSlots.comp hReset).comp (hField 0)).append (hSlots.comp hSeed)).append
      ((hSlots.comp hData).comp (hField 0)),?_⟩
  intro v hv order
  let w := tup [unary (7^v),[order]]
  have hWidth : field 0 w = unary (7^v) := hF 0 ![unary (7^v),[order]]
  change slots (reset (field 0 w)) ++ slots (seed w) ++ slots (dataWord (field 0 w)) = _
  rw [hWidth,hr v,hs v hv order,hd v hv,ht,ht,ht]
  have hFlat {n : ℕ} (g : List (Instr n)) : (g.map (fun x => [x])).flatten = g := by
    simpa only [List.flatMap] using List.flatMap_singleton' g
  simp only [hFlat,unpermutedPreparationWord,List.map_append,tup,List.flatMap_append]

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPrivatePermutationProgram


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

private def cvqcPrivate10_permutationRecords {n : ℕ} (π : Equiv.Perm (Fin n)) : Str :=
  tup ((fixedAdjacentSwitches (List.ofFn π)).map neighboringSwitchCode)

private theorem cvqcPrivate10_onePermutedBlock_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (π : Equiv.Perm (Fin (3*7^v))) (j : Fin k.logicalWires),
      f (tup [tup [unary (7^v),unary j.val],cvqcPrivate10_permutationRecords π]) =
        tup (((fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (k.blockWithControl v j)))).map
          brickworkGateSlotCode) := by
  obtain ⟨slot,hSlot,hs⟩ := placedSwitchSlots_polytime k
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hSlot
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => map (join (selfDelim (field 0 w) ++ field 1 w)),
    hMap.comp (hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))),?_⟩
  intro v π j
  let header := tup [unary (7^v),unary j.val]
  let word := cvqcPrivate10_permutationRecords π
  let w := tup [header,word]
  let ss := fixedAdjacentSwitches (List.ofFn π)
  let placed (s : {s // s ∈ ss}) :=
    (expandPermutationSwitch s.val (neighboringSlot_inBounds π s.val s.property)).map
      (Option.map (Steane.embedInstr (k.blockWithControl v j)))
  change map (join (selfDelim (field 0 w) ++ field 1 w)) = _
  rw [show field 0 w = header from hF 0 ![header,word],show field 1 w = word from hF 1 ![header,word],
    show word = tup (ss.map neighboringSwitchCode) from rfl,hj,hm,List.flatMap_map,List.flatMap_map]
  have hEach (s : {s // s ∈ ss}) :
      slot (tup [header,neighboringSwitchCode s.val]) = tup ((placed s).map brickworkGateSlotCode) :=
    hs v j s.val (neighboringSlot_inBounds π s.val s.property)
  have hAttach :
      ss.flatMap (fun s => slot (tup [header,neighboringSwitchCode s])) =
        ss.attach.flatMap (fun s => slot (tup [header,neighboringSwitchCode s.val])) := by
    change (ss.map _).flatten = (ss.attach.map _).flatten
    exact congrArg List.flatten (List.attach_map_val (l := ss)
      (f := fun s => slot (tup [header,neighboringSwitchCode s]))).symm
  change ss.flatMap (fun s => slot (tup [header,neighboringSwitchCode s])) = _
  rw [hAttach,List.flatMap_congr (fun s _ => hEach s)]
  have hOptions : (fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (k.blockWithControl v j))) =
      ss.attach.flatMap placed := by
    simp only [fixedSecretPermutationSlots,List.map_flatMap,placed,ss]
  rw [hOptions]
  simp only [tup,List.map_flatMap,List.flatMap_map,List.flatMap_assoc]

private theorem cvqcPrivate10_permutationSlotsFromRecords_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (π : Equiv.Perm (Fin (3*7^v))),
      f (tup [unary (7^v),cvqcPrivate10_permutationRecords π]) = tup ((k.privatePermutation v π).map brickworkGateSlotCode) := by
  obtain ⟨block,hBlock,hb⟩ := cvqcPrivate10_onePermutedBlock_polytime k
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let packet (w : Str) := tup [tup [field 0 (field 0 w),field 1 w],field 1 (field 0 w)]
  have hPacket : PolyTimeComputable packet :=
    (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 ((hField 1).comp (hField 0))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime (hBlock.comp hPacket)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  let length := StringTransducers.rewriteBits (unary k.logicalWires) [] (fun _ => [])
  have hId : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  have hLen : PolyTimeComputable length := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [identity w,length w]),hLoop.comp (hId.tup2 hLen),?_⟩
  intro v π
  let w := tup [unary (7^v),cvqcPrivate10_permutationRecords π]
  let typed (j : Fin k.logicalWires) :=
    (fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (k.blockWithControl v j)))
  have atBlock (j : Fin k.logicalWires) : block (packet (tup [w,unary j.val])) = tup ((typed j).map brickworkGateSlotCode) := by
    change block (tup [tup [field 0 (field 0 (tup [w,unary j.val])),field 1 (tup [w,unary j.val])],
      field 1 (field 0 (tup [w,unary j.val]))]) = _
    rw [show field 0 (tup [w,unary j.val]) = w from hF 0 ![w,unary j.val],
      show field 1 (tup [w,unary j.val]) = unary j.val from hF 1 ![w,unary j.val],
      show field 0 w = unary (7^v) from hF 0 ![unary (7^v),cvqcPrivate10_permutationRecords π],
      show field 1 w = cvqcPrivate10_permutationRecords π from hF 1 ![unary (7^v),cvqcPrivate10_permutationRecords π],hb v π j]
  change loop (tup [identity w,length w]) = _
  rw [show identity w = w by simp [identity,StringTransducers.rewriteBits],
    show length w = unary k.logicalWires by simp [length,StringTransducers.rewriteBits],hl,
    ← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange k.logicalWires).flatMap (fun j => block (packet (tup [w,unary j.val]))) = _
  rw [List.flatMap_congr (fun j _ => atBlock j)]
  simp only [privatePermutation,List.ofFn_eq_map,List.map_flatten,List.map_map,tup,List.flatMap,
    Function.comp_def,typed]
  have hFlatten (xs : List (List (List Bool))) : (xs.map List.flatten).flatten = xs.flatten.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,ih]
  simpa only [List.map_map,Function.comp_def,typed] using
    hFlatten ((List.finRange k.logicalWires).map (fun j => (typed j).map (selfDelim ∘ brickworkGateSlotCode)))

/-- Select the shared code permutation using the original bounded fair
tape and compile its literal native slots on each block. -/
theorem privatePermutationSlotsFromTape_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v width (bits : Qubits ((3*7^v)*width)),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) width bits)
      f (tup [unary (7^v),tup [List.ofFn bits,unary 0,unary width]]) =
        tup ((k.privatePermutation v π).map brickworkGateSlotCode) := by
  obtain ⟨records,hRecords,hr⟩ := fixedAdjacentSwitchRecordsFromTape_polytime
  obtain ⟨slots,hSlots,hs⟩ := cvqcPrivate10_permutationSlotsFromRecords_polytime k
  obtain ⟨length,hLength,hl⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let blockCount (w : Str) := length (selfDelim (field 0 w))
  have hCount : PolyTimeComputable blockCount := hLength.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let code (w : Str) := records (tup [field 1 w,blockCount w])
  have hCode : PolyTimeComputable code := hRecords.comp ((hField 1).tup2 hCount)
  refine ⟨fun w => slots (tup [field 0 w,code w]),hSlots.comp ((hField 0).tup2 hCode),?_⟩
  intro v width bits π
  let priorityTape := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [unary (7^v),priorityTape]
  have h0 : field 0 w = unary (7^v) := hF 0 ![unary (7^v),priorityTape]
  have h1 : field 1 w = priorityTape := hF 1 ![unary (7^v),priorityTape]
  have hn : blockCount w = unary (3*7^v) := by
    change length (selfDelim (field 0 w)) = _
    rw [h0]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using hl (fun _ : Fin 1 => 7^v)
  have hCodeEq : code w = cvqcPrivate10_permutationRecords π := by
    change records (tup [field 1 w,blockCount w]) = _
    rw [h1,hn]
    exact hr (3*7^v) width bits
  change slots (tup [field 0 w,code w]) = _
  rw [h0,hCodeEq,hs v π]

/-- Compile the exact brickwork angles of an encoded resource. The
permutation tape is shared across blocks and the order bit across copies. -/
theorem preparationAngleWord_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ width order (bits : Qubits ((3*7^v)*width)),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) width bits)
      f (tup [unary (7^v),[order],tup [List.ofFn bits,unary 0,unary width]]) =
        mbqcAnglesWord (fixedGateSlotCopyPlan (k.preparationSlots v π order) none).angles := by
  obtain ⟨ordinary,hOrdinary,ho⟩ := unpermutedPreparationSlots_polytime k
  obtain ⟨perm,hPerm,hp⟩ := privatePermutationSlotsFromTape_polytime k
  obtain ⟨angles,hAngles,ha⟩ := brickworkFixedGateSlotsAngleWord_polytime
  obtain ⟨width,hWidth,hw⟩ := add (mul (constant k.logicalWires) (mul (constant 3) (argument (0 : Fin 1)))) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let rows (w : Str) := width (selfDelim (field 0 w))
  have hRows : PolyTimeComputable rows := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let slots (w : Str) := ordinary (tup [field 0 w,field 1 w]) ++ perm (tup [field 0 w,field 2 w])
  have hSlots : PolyTimeComputable slots :=
    (hOrdinary.comp ((hField 0).tup2 (hField 1))).append (hPerm.comp ((hField 0).tup2 (hField 2)))
  refine ⟨fun w => angles (tup [rows w,slots w]),hAngles.comp (hRows.tup2 hSlots),?_⟩
  intro v hv pWidth order bits π
  let seed := tup [List.ofFn bits,unary 0,unary pWidth]
  let w := tup [unary (7^v),[order],seed]
  have h0 : field 0 w = unary (7^v) := hF 0 ![unary (7^v),[order],seed]
  have h1 : field 1 w = [order] := hF 1 ![unary (7^v),[order],seed]
  have h2 : field 2 w = seed := hF 2 ![unary (7^v),[order],seed]
  have hRowsEq : rows w = unary (k.physicalWires v) := by
    change width (selfDelim (field 0 w)) = _
    rw [h0]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      PreparationTreeKind.physicalWires] using hw (fun _ : Fin 1 => 7^v)
  have hSlotEq : slots w = tup ((k.preparationSlots v π order).map brickworkGateSlotCode) := by
    change ordinary (tup [field 0 w,field 1 w]) ++ perm (tup [field 0 w,field 2 w]) = _
    rw [h0,h1,h2,ho v hv order,hp v pWidth bits]
    simp only [unpermutedPreparationWord,preparationSlots,List.map_append,List.map_map,tup,
      List.flatMap_append,Function.comp_def]
    rfl
  change angles (tup [rows w,slots w]) = _
  rw [hRowsEq,hSlotEq,ha]
  rfl

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparationReadout


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- Distillation consumes the encoded resource rows. The common permutation
control and the two brickwork padding rows have no distillation addresses. -/
def PreparationTreeKind.resourceRows (k : PreparationTreeKind) (v : ℕ) : ℕ :=
  k.logicalWires*(3*7^v)

theorem PreparationTreeKind.resourceRows_le (k : PreparationTreeKind) (v : ℕ) :
    k.resourceRows v ≤ (k.dimensions v).1 := by
  simp only [PreparationTreeKind.resourceRows,PreparationTreeKind.dimensions,PreparationTreeKind.physicalWires]
  omega

def preparationResourceWire {n : ℕ} (k : PreparationTreeKind) (v base : ℕ)
    (p : MBQCVerifierCopy) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) : Fin (k.resourceRows v) ↪ Fin n :=
  let hCols : 0 < p.layout.columns := by
    have h : p.layout.columns = (k.dimensions v).2 := congrArg Prod.snd hShape
    rw [h]
    simp [PreparationTreeKind.dimensions]
  let hRows : k.resourceRows v ≤ p.layout.rows := by
    have h : p.layout.rows = (k.dimensions v).1 := congrArg Prod.fst hShape
    rw [h]
    exact k.resourceRows_le v
  (Fin.castLEEmb hRows).trans (mbqcOutputWire base p hCols hFit)

/-- The flattened selected output uses the same address as the native
trap block for each logical resource wire and each of its permuted sites. -/
theorem preparationResourceWire_block {n : ℕ} (k : PreparationTreeKind) (v base : ℕ)
    (p : MBQCVerifierCopy) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n)
    (logical : Fin k.logicalWires) (q : Fin (3*7^v)) :
    (preparationResourceWire k v base p hShape hFit (finProdFinEquiv (logical,q))).val =
      base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+(k.physicalBlock v logical q).val := rfl

private theorem cvqcPrivate11_wireList_take {n : ℕ} (l : List (Fin n)) (count : ℕ) :
    tup ((l.map fun j => unary j.val).take count) = wireList (l.take count) := by
  simp only [wireList,List.map_take]

/-- Restrict the wire and key banks together. The authenticated supply gets
exactly the rows available to the trap-code routines, in their original order. -/
theorem preparationResourceRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (k : PreparationTreeKind) (v : ℕ) (copies : List MBQCVerifierCopy) (i : Fin copies.length)
        (keys : List Str) (base n : ℕ),
        let p := copies[i]
        let first := mbqcTerminalKeyIndex copies i.val 0
        ∀ (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
          (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n),
          first+p.layout.rows ≤ keys.length →
          f (tup [UnaryTupleArithmetic.input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ),
            unary first,tup keys,unary (k.resourceRows v)]) =
            tup [wireList (List.ofFn (preparationResourceWire k v base p hShape hFit)),
              tup ((keys.drop first).take (k.resourceRows v))] := by
  obtain ⟨output,hOutput,ho⟩ := mbqcOutputRecord_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let whole (w : Str) := output (tup [field 0 w,field 1 w,field 2 w])
  have hWhole : PolyTimeComputable whole := by
    apply hOutput.comp
    apply UnaryTupleArithmetic.tuple_polytime [field 0,field 1,field 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hField _
  let active (j : Fin 2) (w : Str) := take (tup [pair j (whole w),field 3 w])
  have hActive (j : Fin 2) : PolyTimeComputable (active j) :=
    hTake.comp (((hPair j).comp hWhole).tup2 (hField 3))
  refine ⟨fun w => tup [active 0 w,active 1 w],(hActive 0).tup2 (hActive 1),?_⟩
  intro k v copies i keys base n p first hShape hFit hKeys
  let request := UnaryTupleArithmetic.input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ)
  let a : Fin 4 → Str := ![request,unary first,tup keys,unary (k.resourceRows v)]
  let w := tup (List.ofFn a)
  have hColumns : 0 < p.layout.columns := by
    have h : p.layout.columns = (k.dimensions v).2 := congrArg Prod.snd hShape
    rw [h]
    simp [PreparationTreeKind.dimensions]
  have hRows : k.resourceRows v ≤ p.layout.rows := by
    have h : p.layout.rows = (k.dimensions v).1 := congrArg Prod.fst hShape
    rw [h]
    exact k.resourceRows_le v
  let wires := List.ofFn (mbqcOutputWire base p hColumns hFit)
  let bank := (keys.drop first).take p.layout.rows
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hWholeEq : whole w = tup [wireList wires,tup bank] := by
    change output (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    exact ho copies i keys base n hColumns hFit hKeys
  have hWiresEq : wires.take (k.resourceRows v) =
      List.ofFn (preparationResourceWire k v base p hShape hFit) := by
    apply List.ext_getElem
    · simp [wires,Nat.min_eq_left hRows]
    · intro j hj hk
      rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
      rfl
  have hFirst : active 0 w = wireList (List.ofFn (preparationResourceWire k v base p hShape hFit)) := by
    change take (tup [pair 0 (whole w),field 3 w]) = _
    rw [hWholeEq,show pair 0 (tup [wireList wires,tup bank]) = wireList wires from hP 0 ![wireList wires,tup bank],
      show field 3 w = unary (k.resourceRows v) from hA 3]
    rw [show wireList wires = tup (wires.map fun j => unary j.val) from rfl,ht _ _ (by simp [wires,hRows]),
      cvqcPrivate11_wireList_take,hWiresEq]
  have hBank : bank.length = p.layout.rows := by
    simp only [bank,List.length_take,List.length_drop]
    omega
  have hSecond : active 1 w = tup ((keys.drop first).take (k.resourceRows v)) := by
    change take (tup [pair 1 (whole w),field 3 w]) = _
    rw [hWholeEq,show pair 1 (tup [wireList wires,tup bank]) = tup bank from hP 1 ![wireList wires,tup bank],
      show field 3 w = unary (k.resourceRows v) from hA 3,ht _ _ (hBank ▸ hRows)]
    simp only [bank,List.take_take,Nat.min_eq_left hRows]
  change tup [active 0 w,active 1 w] = _
  rw [hFirst,hSecond]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedResourceRecord


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The authenticated row count omits the shared permutation control and
both padding rows, for each resource kind. -/
theorem preparationResourceRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v k, f (tup [unary (7^v),PreparationTreeKind.code k]) = unary (k.resourceRows v) := by
  obtain ⟨kind,hKind,hk⟩ := preparationKindData_polytime
  obtain ⟨wires,hWires,hw⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨rows,hRows,hr⟩ := mul (argument (0 : Fin 2)) (mul (constant 3) (argument 1))
  choose inputField hInput hI using (fun i : Fin 2 => tupField_polytime i)
  let logical := wires ∘ kind ∘ inputField 1
  have hLogical : PolyTimeComputable logical := hWires.comp (hKind.comp (hInput 1))
  refine ⟨fun w => rows (tup [logical w,inputField 0 w]),hRows.comp (hLogical.tup2 (hInput 0)),?_⟩
  intro v k
  let w := tup [unary (7^v),k.code]
  have hLog : logical w = unary k.logicalWires := by
    change wires (kind (inputField 1 w)) = _
    rw [show inputField 1 w = k.code from hI 1 ![unary (7^v),k.code],hk]
    exact hw (fun j => unary (preparationKindData k j))
  change rows (tup [logical w,inputField 0 w]) = _
  rw [hLog,show inputField 0 w = unary (7^v) from hI 0 ![unary (7^v),k.code]]
  exact hr ![k.logicalWires,7^v]

/-- The authenticated wire addresses and their private keys for one
selected copy of the common preparation roster. -/
def preparationSelectedResourceRecord (k : PreparationTreeKind) (v base firstKey : ℕ)
    (p : MBQCVerifierCopy) (keys : List Str) : Str :=
  tup [tup ((List.range (k.resourceRows v)).map fun row =>
      unary (base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row)),
    tup ((keys.drop firstKey).take (k.resourceRows v))]

theorem preparationSelectedResourceRecord_eq {n : ℕ} (k : PreparationTreeKind) (v base firstKey : ℕ)
    (p : MBQCVerifierCopy) (keys : List Str) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) :
    preparationSelectedResourceRecord k v base firstKey p keys =
      tup [wireList (List.ofFn (preparationResourceWire k v base p hShape hFit)),
        tup ((keys.drop firstKey).take (k.resourceRows v))] := by
  have hWords : (List.range (k.resourceRows v)).map (fun row =>
        unary (base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row)) =
      (List.ofFn (preparationResourceWire k v base p hShape hFit)).map (fun i => unary i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_ofFn]
      rfl
  unfold preparationSelectedResourceRecord wireList
  rw [hWords]

/-- Address a selected copy by its global index, and use the same index
in the chronological copy table and terminal key table. -/
theorem preparationSelectedResourceRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) (v base n : ℕ) (copies : List MBQCVerifierCopy) (keys : List Str) (i : Fin copies.length),
      let p := copies[i]
      let firstKey := mbqcTerminalKeyIndex copies i.val 0
      (p.layout.rows,p.layout.columns) = k.dimensions v →
      base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n →
      firstKey+p.layout.rows ≤ keys.length →
      f (tup [tup [unary (7^v),k.code],unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary i.val]) =
        preparationSelectedResourceRecord k v base firstKey p keys := by
  obtain ⟨resource,hResource,hr⟩ := preparationResourceRecord_polytime
  obtain ⟨rows,hRows,hrc⟩ := preparationResourceRows_polytime
  obtain ⟨term,hTerm,ht⟩ := MBQCVerifierCopy.orderedTerminalRounds_polytime
  obtain ⟨take,hTake,hp⟩ := tuplePrefix_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose coord hCoord hC using (fun j : Fin 5 => tupField_polytime j)
  let copyWord := pair 0 ∘ field 2
  let keyWord := pair 1 ∘ field 2
  have hCopies : PolyTimeComputable copyWord := (hPair 0).comp (hField 2)
  have hKeys : PolyTimeComputable keyWord := (hPair 1).comp (hField 2)
  let copy (w : Str) := lookup (tup [field 3 w,copyWord w])
  have hCopy : PolyTimeComputable copy := hLookup.comp ((hField 3).tup2 hCopies)
  let number (j : Fin 5) := coord j ∘ pair 0 ∘ copy
  have hNumber (j : Fin 5) : PolyTimeComputable (number j) := (hCoord j).comp ((hPair 0).comp hCopy)
  let request (w : Str) := tup [field 1 w,number 2 w,number 0 w,number 1 w]
  have hRequest : PolyTimeComputable request := by
    apply tuple_polytime [field 1,number 2,number 0,number 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hNumber 2
    · exact hNumber 0
    · exact hNumber 1
  let start (w : Str) := StringTransducers.unpackTuple (take (tup [term (copyWord w),field 3 w]))
  have hStart : PolyTimeComputable start := StringTransducers.unpackTuple_polytime.comp
    (hTake.comp ((hTerm.comp hCopies).tup2 (hField 3)))
  let args (w : Str) := tup [request w,start w,keyWord w,rows (field 0 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [request,start,keyWord,rows ∘ field 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRequest
    · exact hStart
    · exact hKeys
    · exact hRows.comp (hField 0)
  refine ⟨resource ∘ args,hResource.comp hArgs,?_⟩
  intro k v base n copies keys i p firstKey hShape hFit hBank
  let copiesCode := tup (copies.map MBQCVerifierCopy.code)
  let keyCode := tup keys
  let bank := tup [copiesCode,keyCode]
  let a : Fin 4 → Str := ![tup [unary (7^v),k.code],unary base,bank,unary i.val]
  let w := tup (List.ofFn a)
  let coords : Fin 5 → ℕ := ![p.layout.rows,p.layout.columns,p.layout.firstVertex,p.layout.firstMask,p.layout.firstRound]
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCopyWord : copyWord w = copiesCode := by
    change pair 0 (field 2 w) = _
    rw [show field 2 w = bank from hA 2]
    exact hP 0 ![copiesCode,keyCode]
  have hKeyWord : keyWord w = keyCode := by
    change pair 1 (field 2 w) = _
    rw [show field 2 w = bank from hA 2]
    exact hP 1 ![copiesCode,keyCode]
  have hCopyAt : copy w = p.code := by
    change lookup (tup [field 3 w,copyWord w]) = _
    rw [show field 3 w = unary i.val from hA 3,hCopyWord,show copiesCode = tup (copies.map MBQCVerifierCopy.code) from rfl,
      hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  have hCoordEq (j : Fin 5) : number j w = unary (coords j) := by
    change coord j (pair 0 (copy w)) = _
    rw [hCopyAt,show pair 0 p.code = input coords from hP 0 ![input coords,[p.choice.isReal]]]
    exact hC j (fun l => unary (coords l))
  have hStartEq : start w = unary firstKey := by
    change StringTransducers.unpackTuple (take (tup [term (copyWord w),field 3 w])) = _
    let sizes := copies.map MBQCVerifierCopy.terminalRounds
    rw [hCopyWord,show copiesCode = tup (copies.map MBQCVerifierCopy.code) from rfl,ht,
      show field 3 w = unary i.val from hA 3,hp _ _ (by simpa only [List.length_map] using i.isLt.le),
      ← List.map_take,StringTransducers.unpackTuple_tup]
    change ((sizes.take i.val).map unary).flatten = unary ((sizes.take i.val).sum+0)
    rw [Nat.add_zero]
    induction sizes.take i.val with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.flatten_cons,ih,List.sum_cons]
      exact (List.replicate_add a as.sum true).symm
  have hReq : request w = input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ) := by
    change tup [field 1 w,number 2 w,number 0 w,number 1 w] = _
    rw [show field 1 w = unary base from hA 1,show number 2 w = unary p.layout.firstVertex from hCoordEq 2,
      show number 0 w = unary p.layout.rows from hCoordEq 0,show number 1 w = unary p.layout.columns from hCoordEq 1]
    rfl
  change resource (tup [request w,start w,keyWord w,rows (field 0 w)]) = _
  rw [hReq,hStartEq,hKeyWord,show field 0 w = tup [unary (7^v),k.code] from hA 0,hrc]
  exact (hr k v copies i keys base n hShape hFit hBank).trans
    (preparationSelectedResourceRecord_eq k v base firstKey p keys hShape hFit).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedRunBank


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem cvqcPrivate13_selectedResourceFromRunIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (k : PreparationTreeKind) (v base n first slot : ℕ) (copies : List MBQCVerifierCopy) (keys : List Str)
        (hIndex : first+slot < copies.length),
        let i : Fin copies.length := ⟨first+slot,hIndex⟩
        let p := copies[i]
        let keyIndex := mbqcTerminalKeyIndex copies i.val 0
        (p.layout.rows,p.layout.columns) = k.dimensions v →
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n →
        keyIndex+p.layout.rows ≤ keys.length →
        f (tup [tup [tup [unary (7^v),k.code],unary base,
          tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary first],unary slot]) =
          preparationSelectedResourceRecord k v base keyIndex p keys := by
  obtain ⟨emit,hEmit,he⟩ := preparationSelectedResourceRecord_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let copied (j : Fin 4) := field j ∘ outer 0
  have hCopied (j : Fin 4) : PolyTimeComputable (copied j) := (hField j).comp (hOuter 0)
  let index (w : Str) := copied 3 w ++ outer 1 w
  have hIndex : PolyTimeComputable index := (hCopied 3).append (hOuter 1)
  let args (w : Str) := tup [copied 0 w,copied 1 w,copied 2 w,index w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [copied 0,copied 1,copied 2,index]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hCopied 0
    · exact hCopied 1
    · exact hCopied 2
    · exact hIndex
  refine ⟨emit ∘ args,hEmit.comp hArgs,?_⟩
  intro k v base n first slot copies keys hi i p keyIndex hShape hFit hKey
  let params := tup [unary (7^v),k.code]
  let bank := tup [tup (copies.map MBQCVerifierCopy.code),tup keys]
  let a : Fin 4 → Str := ![params,unary base,bank,unary first]
  let head := tup (List.ofFn a)
  let w := tup [head,unary slot]
  have h0 : outer 0 w = head := hO 0 ![head,unary slot]
  have h1 : outer 1 w = unary slot := hO 1 ![head,unary slot]
  have hValue (j : Fin 4) : copied j w = a j := by
    change field j (outer 0 w) = _
    rw [h0]
    exact hF j a
  have hIndexEq : index w = unary (first+slot) := by
    change copied 3 w ++ outer 1 w = _
    rw [show copied 3 w = unary first from hValue 3,h1]
    exact (List.replicate_add first slot true).symm
  change emit (tup [copied 0 w,copied 1 w,copied 2 w,index w]) = _
  rw [show copied 0 w = params from hValue 0,show copied 1 w = unary base from hValue 1,
    show copied 2 w = bank from hValue 2,hIndexEq]
  exact he k v base n copies keys i hShape hFit hKey

/-- The leaves keep the order of the private preparation reveal within the
run and the public roster offset determines each copy's global address. -/
def preparationSelectedRunBank (k : PreparationTreeKind) (v base first : ℕ)
    (copies : List MBQCVerifierCopy) (keys : List Str) (selected : List ℕ) : List Str :=
  selected.map fun j =>
    let i := first+j
    let p := copies.getD i ⟨⟨0,0,0,0,0⟩,.trap false⟩
    preparationSelectedResourceRecord k v base (mbqcTerminalKeyIndex copies i 0) p keys

/-- Compile the complete ordered leaf supply for one selected preparation
run using the real-copy indices disclosed by that run. -/
theorem preparationSelectedRunBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) (v base n first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Str) (selected : List ℕ),
      (∀ j ∈ selected, ∃ h : first+j < copies.length,
        let p := copies[first+j]'h
        (p.layout.rows,p.layout.columns) = k.dimensions v ∧
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n ∧
        mbqcTerminalKeyIndex copies (first+j) 0+p.layout.rows ≤ keys.length) →
      f (selfDelim (tup [tup [unary (7^v),k.code],unary base,
        tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary first]) ++ tup (selected.map unary)) =
        tup (preparationSelectedRunBank k v base first copies keys selected) := by
  obtain ⟨emit,hEmit,he⟩ := cvqcPrivate13_selectedResourceFromRunIndex_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hEmit)
  refine ⟨map ∘ share,hMap.comp hShare,?_⟩
  intro k v base n first copies keys selected h
  let header := tup [tup [unary (7^v),k.code],unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary first]
  change map (share (selfDelim header ++ tup (selected.map unary))) = _
  rw [hs,hm,List.flatMap_map,List.flatMap_map]
  have hAt (j : ℕ) (hj : j ∈ selected) : emit (tup [header,unary j]) =
      preparationSelectedResourceRecord k v base (mbqcTerminalKeyIndex copies (first+j) 0)
        (copies.getD (first+j) ⟨⟨0,0,0,0,0⟩,.trap false⟩) keys := by
    obtain ⟨hi,hShape,hFit,hKey⟩ := h j hj
    rw [List.getD_eq_getElem _ _ hi]
    exact he k v base n first j copies keys hi hShape hFit hKey
  change selected.flatMap (fun j => selfDelim (emit (tup [header,unary j]))) = _
  rw [List.flatMap_congr (fun j hj => congrArg selfDelim (hAt j hj))]
  simp only [tup,preparationSelectedRunBank,List.flatMap_map]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedRosterBank


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The two public fields of one terminal reveal: its mask and increasing
list of selected copy indices. -/
abbrev PreparationRevealRow := Str × List ℕ

def preparationRevealRowCode (row : PreparationRevealRow) : Str := tup [row.1,tup (row.2.map unary)]

def preparationRevealCopyOffset (rows : List PreparationRevealRow) (i : ℕ) : ℕ :=
  ((rows.take i).map fun row => row.1.length).sum

private theorem cvqcPrivate14_preparationRevealMaskSize_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows : List PreparationRevealRow, f (tup (rows.map preparationRevealRowCode)) =
      unary ((rows.map fun row => row.1.length).sum) := by
  obtain ⟨mask,hMask,hm⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (unaryLength_polytime.comp hMask)
  refine ⟨f,hf,?_⟩
  intro rows
  have hMaskAt (p : PreparationRevealRow) : mask (preparationRevealRowCode p) = p.1 := hm ![p.1,tup (p.2.map unary)]
  rw [h,List.flatMap_map]
  simp only [Function.comp_apply,hMaskAt]
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,ih]
    exact (List.replicate_add p.1.length (ps.map fun row => row.1.length).sum true).symm

/-- Organize the authenticated leaves per preparation job, preserving
both the announced leaf order and the original job order. -/
def preparationSelectedRosterBank (v base : ℕ) (jobs : List PreparationTreeKind) (reveals : List PreparationRevealRow)
    (copies : List MBQCVerifierCopy) (keys : List Str) : List Str :=
  (List.range jobs.length).map fun i =>
    tup (preparationSelectedRunBank (jobs.getD i .zero) v base (preparationRevealCopyOffset reveals i) copies keys
      (reveals.getD i ([],[])).2)

/-- The full resource handoff is computed by a single polynomial-time pass
that uses prior copy counts to translate every local reveal index. -/
theorem preparationSelectedRosterBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v base n (jobs : List PreparationTreeKind) (reveals : List PreparationRevealRow)
      (copies : List MBQCVerifierCopy) (keys : List Str),
      jobs.length = reveals.length →
      (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
        let pos := preparationRevealCopyOffset reveals i.val + j
        ∃ h : pos < copies.length,
          let p := copies[pos]'h
          (p.layout.rows,p.layout.columns) = jobs[i].dimensions v ∧
          base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n ∧
          mbqcTerminalKeyIndex copies pos 0+p.layout.rows ≤ keys.length) →
      f (tup [unary (7^v),unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys],
        preparationJobsCode jobs,tup (reveals.map preparationRevealRowCode),unary jobs.length]) =
        tup (preparationSelectedRosterBank v base jobs reveals copies keys) := by
  obtain ⟨render,hRender,hr⟩ := preparationSelectedRunBank_polytime
  obtain ⟨width,hWidth,hw⟩ := cvqcPrivate14_preparationRevealMaskSize_polytime
  obtain ⟨prefixRows,hPrefix,hp⟩ := tuplePrefix_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 6 => tupField_polytime i)
  let arg (i : Fin 6) := field i ∘ outer 0
  have hArg (i : Fin 6) : PolyTimeComputable (arg i) := (hField i).comp (hOuter 0)
  let atIndex (i : Fin 6) (w : Str) := lookup (tup [outer 1 w,arg i w])
  have hAtIndex (i : Fin 6) : PolyTimeComputable (atIndex i) := hLookup.comp ((hOuter 1).tup2 (hArg i))
  let selected := outer 1 ∘ atIndex 4
  have hSelected : PolyTimeComputable selected := (hOuter 1).comp (hAtIndex 4)
  let start (w : Str) := width (prefixRows (tup [arg 4 w,outer 1 w]))
  have hStart : PolyTimeComputable start := hWidth.comp (hPrefix.comp ((hArg 4).tup2 (hOuter 1)))
  let resource (w : Str) := tup [arg 0 w,atIndex 3 w]
  have hResource : PolyTimeComputable resource := (hArg 0).tup2 (hAtIndex 3)
  let header (w : Str) := tup [resource w,arg 1 w,arg 2 w,start w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [resource,arg 1,arg 2,start]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hResource
    · exact hArg 1
    · exact hArg 2
    · exact hStart
  let row (w : Str) := selfDelim (render (selfDelim (header w) ++ selected w))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hRender.comp ((StringTransducers.selfDelim_polytime.comp hHeader).append hSelected))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,field 5 w]),hLoop.comp (hIdent.tup2 (hField 5)),?_⟩
  intro v base n jobs reveals copies keys hLen hValid
  let bank := tup [tup (copies.map MBQCVerifierCopy.code),tup keys]
  let a : Fin 6 → Str := ![unary (7^v),unary base,bank,preparationJobsCode jobs,
    tup (reveals.map preparationRevealRowCode),unary jobs.length]
  let input := tup (List.ofFn a)
  have hRowAt (i : ℕ) (hi : i < jobs.length) :
      row (tup [input,unary i]) = selfDelim (tup (preparationSelectedRunBank (jobs.getD i .zero) v base
        (preparationRevealCopyOffset reveals i) copies keys (reveals.getD i ([],[])).2)) := by
    let w := tup [input,unary i]
    let ix : Fin jobs.length := ⟨i,hi⟩
    have hRi : i < reveals.length := hLen ▸ hi
    let r := reveals[i]
    have h0 : outer 0 w = input := hO 0 ![input,unary i]
    have h1 : outer 1 w = unary i := hO 1 ![input,unary i]
    have hA (j : Fin 6) : arg j w = a j := by
      change field j (outer 0 w) = _
      rw [h0]
      exact hF j a
    have hRecord : atIndex 4 w = preparationRevealRowCode r := by
      change lookup (tup [outer 1 w,arg 4 w]) = _
      rw [h1,show arg 4 w = tup (reveals.map preparationRevealRowCode) from hA 4,
        hl _ _ (by simpa only [List.length_map] using hRi),List.getElem_map]
    have hSelectedEq : selected w = tup (r.2.map unary) := by
      change outer 1 (atIndex 4 w) = _
      rw [hRecord]
      exact hO 1 ![r.1,tup (r.2.map unary)]
    have hKind : atIndex 3 w = jobs[i].code := by
      change lookup (tup [outer 1 w,arg 3 w]) = _
      rw [h1,show arg 3 w = tup (jobs.map PreparationTreeKind.code) from hA 3,
        hl _ _ (by simpa only [List.length_map] using hi),List.getElem_map]
    have hStartEq : start w = unary (preparationRevealCopyOffset reveals i) := by
      change width (prefixRows (tup [arg 4 w,outer 1 w])) = _
      rw [show arg 4 w = tup (reveals.map preparationRevealRowCode) from hA 4,h1,
        hp _ _ (by simpa only [List.length_map] using hRi.le),← List.map_take,hw]
      rfl
    have hHeaderEq : header w = tup [tup [unary (7^v),jobs[i].code],unary base,bank,unary (preparationRevealCopyOffset reveals i)] := by
      change tup [tup [arg 0 w,atIndex 3 w],arg 1 w,arg 2 w,start w] = _
      rw [show arg 0 w = unary (7^v) from hA 0,hKind,show arg 1 w = unary base from hA 1,show arg 2 w = bank from hA 2,hStartEq]
    have hValid' (j : ℕ) (hj : j ∈ r.2) := hValid ix j (by rwa [List.getD_eq_getElem _ _ hRi])
    change selfDelim (render (selfDelim (header w) ++ selected w)) = _
    rw [hHeaderEq,hSelectedEq,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hRi]
    exact congrArg selfDelim (hr jobs[i] v base n (preparationRevealCopyOffset reveals i) copies keys r.2 hValid')
  change loop (tup [ident input,field 5 input]) = _
  rw [show ident input = input by simp [ident,StringTransducers.rewriteBits],show field 5 input = unary jobs.length from hF 5 a,h]
  change ((List.range jobs.length).flatMap fun i => row (tup [input,unary i])) = _
  rw [List.flatMap_congr (fun i hi => hRowAt i (List.mem_range.mp hi))]
  simp only [tup,preparationSelectedRosterBank,List.flatMap_map]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestOutput


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RealCompilerLayout IndependentEnsembleHybrid
open scoped Classical

noncomputable section

/-- Testing a finite set of accepted strings is exactly the sum of their
literal outcome probabilities on the same adaptive physical experiment. -/
theorem runFrom_event_eq_sum (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (start tail : ℕ) (history : Transcript) (ψ : QState P.n) (event : Finset Str) :
    let accept (tr : Transcript) := ((output tr).map (fun s => decide (s ∈ event))).getD false
    runFrom (party next accept) P (some [true]) start tail history ψ =
      ∑ s ∈ event, runFrom (adaptiveParty next output) P (some s) start tail history ψ := by
  intro accept
  change runFrom (adaptiveParty next (fun tr => some [accept tr])) P (some [true]) start tail history ψ = _
  simp only [runFrom_eq_adaptivePaths]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  let leaf := adaptivePath P next start tail path history ψ
  change (if some [accept leaf.1] = some [true] then bornWeight leaf.2 else 0) =
    ∑ s ∈ event, if output leaf.1 = some s then bornWeight leaf.2 else 0
  cases h : output leaf.1 with
  | none => simp [accept,h]
  | some s =>
    by_cases hs : s ∈ event
    · rw [Finset.sum_eq_single_of_mem s hs]
      · simp [accept,h,hs]
      · intro q _ hq
        simp [Ne.symm hq]
    · rw [Finset.sum_eq_zero]
      · simp [accept,h,hs]
      · intro q hq
        have hne : s ≠ q := fun he => hs (he.symm ▸ hq)
        simp [hne]

/-- A lower bound for each accepted output event controls honest rejection
and total variation with the same additive error. The event can group as
many distinct samples as the honest source comparison requires. -/
theorem honest_output_bounds_of_events (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (ε : ℝ)
    (hEvents : ∀ event : Finset Str, (∑ s ∈ event, compiledTargetLaw lam C (some s)) - ε ≤
      ∑ s ∈ event, outDist V P lam C (some s)) :
    outDist V P lam C none ≤ ε ∧
      tvDist (outDist V P lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  let μ := outDist V P lam C
  let ν := compiledTargetLaw lam C
  let delta (z : Option Str) := ν z-μ z
  let deficit (s : Str) := max (delta (some s)) 0
  have hμ : HasSum μ 1 := outDist_hasSum V P lam C
  have hν : HasSum ν 1 := by
    simpa only [ν,compiledTargetLaw_none,add_zero] using
      hasSum_option_real ν (compiledTargetLaw_hasSum_some lam C)
  have hD : HasSum delta 0 := by simpa only [sub_self] using hν.sub hμ
  have hAbs : Summable (fun z => |delta z|) := hD.summable.abs
  have hDeficit : Summable deficit := Summable.of_nonneg_of_le
    (fun _ => le_max_right _ _) (fun s => max_le (le_abs_self _) (abs_nonneg _))
    (hAbs.comp_injective (Option.some_injective Str))
  have hDeficitTotal : (∑' s, deficit s) ≤ ε := by
    apply hDeficit.tsum_le_of_sum_le
    intro event
    let positive := event.filter (fun s => 0 < delta (some s))
    have hSum : ∑ s ∈ event, deficit s = ∑ s ∈ positive, delta (some s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : 0 < delta (some s)
      · rw [if_pos h,show deficit s = _ from max_eq_left h.le]
      · rw [if_neg h,show deficit s = _ from max_eq_right (le_of_not_gt h)]
    rw [hSum,show (∑ s ∈ positive, delta (some s)) =
      (∑ s ∈ positive, ν (some s))-(∑ s ∈ positive, μ (some s)) from
        Finset.sum_sub_distrib (fun s => ν (some s)) (fun s => μ (some s))]
    change (∑ s ∈ positive, ν (some s))-(∑ s ∈ positive, μ (some s)) ≤ ε
    linarith [hEvents positive]
  have hReject : μ none ≤ ∑' s, deficit s := by
    have hSome := hasSum_option_real delta (hD.summable.comp_injective (Option.some_injective Str)).hasSum
    have hNone : delta none = -μ none := by simp [delta,ν,compiledTargetLaw_none]
    have hTotal := hSome.unique hD
    rw [hNone] at hTotal
    change (∑' s : Str, delta (some s)) + -μ none = 0 at hTotal
    have hLe := (hD.summable.comp_injective (Option.some_injective Str)).tsum_le_tsum
      (fun s => le_max_left (delta (some s)) 0) hDeficit
    change (∑' s : Str, delta (some s)) ≤ ∑' s, deficit s at hLe
    linarith
  refine ⟨hReject.trans hDeficitTotal,?_⟩
  let positivePart (z : Option Str) := max (delta z) 0
  have hPositiveNone : positivePart none = 0 := by
    unfold positivePart delta
    rw [show ν none = 0 from compiledTargetLaw_none lam C,zero_sub,max_eq_right]
    exact neg_nonpos.mpr (outDist_nonneg V P lam C none)
  have hPositive : HasSum positivePart (∑' s, deficit s) := by
    simpa only [hPositiveNone,add_zero] using hasSum_option_real positivePart hDeficit.hasSum
  have hAbsIdentity (z : Option Str) : |μ z-ν z| = 2*positivePart z-delta z := by
    rw [abs_sub_comm]
    change |delta z| = 2*max (delta z) 0-delta z
    by_cases h : 0 ≤ delta z
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
    · rw [abs_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h)]
      ring
  have hSum : HasSum (fun z => |μ z-ν z|) (2*(∑' s, deficit s)) := by
    simpa only [hAbsIdentity,sub_zero] using (hPositive.mul_left 2).sub hD
  rw [compiledTargetCircuit_pushSome,tvDist,hSum.tsum_eq]
  linarith

/-- Pull any accepted event back to the original preparation boundary.
The effect includes the literal verifier messages, outputs and physical
reply paths of the full prover continuation. -/
theorem outDist_sum_eq_preparation_event (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (start tail : ℕ) (event : Finset Str)
    (hRounds : V.rounds (commonInput lam C) = start+tail) :
    let x := commonInput lam C
    (∑ s ∈ event, outDist V P lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
      ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 start,
        let tape := List.ofFn seed
        let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
        let accept := fun tr => ((V.output (V.view x tape tr)).map (fun s => decide (s ∈ event))).getD false
        let init := adaptivePath P next 0 start a [] (zeroState P.n)
        (quad (adaptiveEffect P next accept start tail init.1) init.2).re := by
  intro x
  let w := ((2 : ℝ)^V.coinLen x)⁻¹
  let next (seed : Qubits (V.coinLen x)) (tr : Transcript) :=
    (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x)
  let output (seed : Qubits (V.coinLen x)) (tr : Transcript) := V.output (V.view x (List.ofFn seed) tr)
  let accept (seed : Qubits (V.coinLen x)) (tr : Transcript) :=
    ((output seed tr).map (fun s => decide (s ∈ event))).getD false
  let initial (seed : Qubits (V.coinLen x)) (a : Path P 0 start) :=
    adaptivePath P (next seed) 0 start a [] (zeroState P.n)
  have hOut (s : Str) : outDist V P lam C (some s) = w * ∑ seed, ∑ a : Path P 0 start,
    runFrom (adaptiveParty (next seed) (output seed)) P (some s) start tail (initial seed a).1 (initial seed a).2 := by
    unfold outDist
    rw [hRounds]
    refine congrArg (fun z : ℝ => w*z) (Finset.sum_congr rfl fun seed _ => ?_)
    change runFrom (adaptiveParty (next seed) (output seed)) P (some s) 0 (start+tail) [] (zeroState P.n) = _
    simpa only [Nat.zero_add] using
      runFrom_adaptive_splice P (next seed) (output seed) (some s) 0 start tail [] (zeroState P.n)
  simp only [hOut,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let init := initial seed a
  rw [← runFrom_eq_adaptiveEffect]
  exact (runFrom_event_eq_sum P (next seed) (output seed) start tail init.1 init.2 event).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRetainedFourContinuation


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Equal original messages up to a cut and equal effects at the cut
give the same accepted output on an arbitrary incoming density.
The suffix may depend on the complete appended raw transcript. -/
theorem nativeAcceptedOutput_eq_of_sharedPrefix {O : Type*} [DecidableEq O] (P : Prover)
    (nextL nextR : Transcript → Str) (outL outR : Transcript → Option O)
    (start count remaining : ℕ) (left right : Transcript) (o : O)
    (hNext : ∀ tail : Transcript, tail.length < count → nextL (left++tail) = nextR (right++tail))
    (hSuffix : ∀ (tail : Transcript), tail.length = count → ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      nativeAcceptedOutput P nextL outL (start+count) remaining (left++tail) ρ o =
        nativeAcceptedOutput P nextR outR (start+count) remaining (right++tail) ρ o)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeAcceptedOutput P nextL outL start (count+remaining) left ρ o =
      nativeAcceptedOutput P nextR outR start (count+remaining) right ρ o := by
  induction count generalizing start left right ρ with
  | zero => simpa only [List.append_nil,Nat.add_zero,Nat.zero_add] using hSuffix [] rfl ρ
  | succ n ih =>
    let acceptL (tr : Transcript) := decide (outL tr = some o)
    let acceptR (tr : Transcript) := decide (outR tr = some o)
    have hMsg : nextL left = nextR right := by simpa only [List.append_nil] using hNext [] (Nat.zero_lt_succ n)
    have hTail (raw : Str) (τ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
        nativeAcceptedOutput P nextL outL (start+1) (n+remaining) (left++[(nextL left,raw)]) τ o =
        nativeAcceptedOutput P nextR outR (start+1) (n+remaining) (right++[(nextL left,raw)]) τ o := by
      apply ih (start+1) _ _
      · intro tail ht
        simpa only [List.append_assoc] using hNext ([(nextL left,raw)] ++ tail) (by simp; omega)
      · intro tail ht σ
        have he : start+(n+1) = start+1+n := by omega
        simpa only [List.append_assoc,he] using hSuffix ([(nextL left,raw)] ++ tail) (by simp [ht]) σ
    change (adaptiveEffect P nextL acceptL start (n+1+remaining) left * ρ).trace =
      (adaptiveEffect P nextR acceptR start (n+1+remaining) right * ρ).trace
    rw [Nat.succ_add,adaptiveEffect,adaptiveEffect]
    cases hStep : P.steps[start]? with
    | none => rw [← hMsg]; exact hTail [] ρ
    | some step =>
      rw [← hMsg,Matrix.sum_mul,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro a _
      let K := answerOperator step (nextL left) a
      let A := adaptiveEffect P nextL acceptL (start+1) (n+remaining) (left++[(nextL left,List.ofFn a)])
      let B := adaptiveEffect P nextR acceptR (start+1) (n+remaining) (right++[(nextL left,List.ofFn a)])
      have hTrace (E : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
          ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
        calc
          _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
          _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      change ((Kᴴ * A * K) * ρ).trace = ((Kᴴ * B * K) * ρ).trace
      rw [hTrace A,hTrace B]
      exact hTail (List.ofFn a) (K * ρ * Kᴴ)

/-- Once the original prior verifier rejects, every terminal extension
has zero accepted mass, with no condition on the incoming density. -/
theorem nativeAcceptedOutput_zero_of_prior_reject {O : Type*} [DecidableEq O] (P : Prover)
    (next : Transcript → Str) (output : Transcript → Option O) (V : ClassicalVerifier)
    (x tape : Str) (start count : ℕ) (past : Transcript) (hLength : past.length = start)
    (hReject : V.output (V.view x tape past) = none)
    (hPrior : ∀ tr, (output tr).isSome = true →
      (V.output (V.view x tape (tr.take start))).isSome = true) :
    nativeAcceptedOutput P next output start count past = 0 := by
  ext ρ o
  let agree (tr : Transcript) := decide (output tr = some o)
  have hNo (tr : Transcript) (h : past <+: tr) : agree tr = false := by
    have hTake : tr.take start = past := by
      rw [← hLength]
      exact (List.prefix_iff_eq_take.mp h).symm
    have hNot : ¬output tr = some o := by
      intro hs
      have ha := hPrior tr (by rw [hs]; rfl)
      rw [hTake,hReject] at ha
      cases ha
    exact decide_eq_false hNot
  change (adaptiveEffect P next agree start count past * ρ).trace = 0
  rw [adaptiveEffect_zero_of_no_extension P next agree start count past hNo,Matrix.zero_mul,Matrix.trace_zero]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPriorityCoinLaw


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity FiniteDyadicRounding
open scoped Classical

noncomputable section

private def cvqcPrivate17_priorityCoinFiber {A B : Type*} [Fintype A] (emit : A → B) (b : B) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, if emit a = b then 1 else 0

private theorem cvqcPrivate17_priorityCoinFiber_eq_card {A B : Type*} [Fintype A] (emit : A → B) (b : B) :
    cvqcPrivate17_priorityCoinFiber emit b = (Fintype.card {a // emit a = b} : ℝ) / Fintype.card A := by
  unfold cvqcPrivate17_priorityCoinFiber
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter,div_eq_mul_inv,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [mul_comm]

private theorem cvqcPrivate17_uniform_map_expectation {A B : Type*} [Fintype A] [Fintype B]
    (emit : A → B) (test : B → ℝ) :
    (∑ b, cvqcPrivate17_priorityCoinFiber emit b * test b) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a, test (emit a) := by
  simp only [cvqcPrivate17_priorityCoinFiber,mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem cvqcPrivate17_uniform_dependent_map_expectation {n : ℕ} (A B : Fin n → Type*)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (emit : ∀ i, A i → B i) (test : (∀ i, B i) → ℝ) :
    (Fintype.card (∀ i, A i) : ℝ)⁻¹ * (∑ a : ∀ i, A i, test (fun i => emit i (a i))) =
      ∑ b : ∀ i, B i, (∏ i, cvqcPrivate17_priorityCoinFiber (emit i) (b i)) * test b := by
  let f (a : ∀ i, A i) (i : Fin n) := emit i (a i)
  rw [← cvqcPrivate17_uniform_map_expectation f test]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp only [cvqcPrivate17_priorityCoinFiber,Fintype.card_pi,Nat.cast_prod,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b
  · rw [if_pos h]
    symm
    exact Finset.prod_eq_one fun i _ => if_pos (congrFun h i)
  · rw [if_neg h]
    have hf : ∃ i, emit i (a i) ≠ b i := by
      by_contra he
      push Not at he
      exact h (funext he)
    obtain ⟨i,hi⟩ := hf
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- The permutation read from one literal finite priority word. -/
def decodePriorityCoin (n bits : ℕ) (seed : Qubits (n*(2*n+bits))) : Equiv.Perm (Fin n) :=
  priorityOrder (priorityTapeEquiv n (2*n+bits) seed)

private theorem cvqcPrivate17_priorityRankEmbedding_fits (n bits : ℕ) : n ≤ 2^(2*n+bits) := by
  have h : n ≤ 2^n := by simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow n 1
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Use distinct priorities equal to the desired ranks. This puts an
exact permutation back into the original fixed-width private tape. -/
def encodePriorityCoin (n bits : ℕ) (π : Equiv.Perm (Fin n)) : Qubits (n*(2*n+bits)) :=
  (priorityTapeEquiv n (2*n+bits)).symm (Fin.castLE (cvqcPrivate17_priorityRankEmbedding_fits n bits) ∘ π)

@[simp] theorem decodePriorityCoin_encode (n bits : ℕ) (π : Equiv.Perm (Fin n)) :
    decodePriorityCoin n bits (encodePriorityCoin n bits π) = π := by
  let e : Fin n ↪ Fin (2^(2*n+bits)) := Fin.castLEEmb (cvqcPrivate17_priorityRankEmbedding_fits n bits)
  have hOrder : priorityOrder (e : Fin n → Fin (2^(2*n+bits))) = Equiv.refl (Fin n) := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [priorityOrder_val]
    unfold priorityRank
    have hPred (j : Fin n) : priorityBefore e j i ↔ j.val < i.val := by
      unfold priorityBefore
      constructor
      · rintro (h | ⟨h,hlt⟩)
        · exact h
        · exact ((ne_of_lt hlt) (e.injective h)).elim
      · exact Or.inl
    simp only [hPred]
    rw [← Fintype.card_subtype]
    let q : {j : Fin n // j.val < i.val} ≃ Fin i.val := {
      toFun := fun j => ⟨j.val.val,j.property⟩
      invFun := fun j => ⟨Fin.castLE i.isLt.le j,j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr q,Fintype.card_fin]
    rfl
  unfold decodePriorityCoin encodePriorityCoin
  rw [Equiv.apply_symm_apply]
  change priorityOrder (e ∘ π) = π
  rw [priorityOrder_precomp e.injective,hOrder,Equiv.trans_refl]

private def cvqcPrivate17_priorityCoinLaw (n bits : ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
  cvqcPrivate17_priorityCoinFiber (decodePriorityCoin n bits) π

private def cvqcPrivate17_uniformPriorityCoin (n : ℕ) (_ : Equiv.Perm (Fin n)) : ℝ := (n.factorial : ℝ)⁻¹

private theorem cvqcPrivate17_priorityCoinLaw_sum (n bits : ℕ) : (∑ π, cvqcPrivate17_priorityCoinLaw n bits π) = 1 := by
  have h := cvqcPrivate17_uniform_map_expectation (decodePriorityCoin n bits) (fun _ => (1 : ℝ))
  have hCard : (Fintype.card (Qubits (n*(2*n+bits))) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Qubits (n*(2*n+bits))) ≠ 0)
  simpa only [cvqcPrivate17_priorityCoinLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hCard] using h

private theorem cvqcPrivate17_uniformPriorityCoin_sum (n : ℕ) : (∑ π, cvqcPrivate17_uniformPriorityCoin n π) = 1 := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  simp only [cvqcPrivate17_uniformPriorityCoin,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ hn]

/-- Round every private priority table at once. The test may use the whole
array jointly, so it may include the acceptance of a later adaptive
interaction with an arbitrary prover. -/
theorem priorityCoinArray_expectation_le (k : ℕ) (size : Fin k → ℕ) (bits : ℕ)
    (test : ((i : Fin k) → Equiv.Perm (Fin (size i))) → ℝ)
    (hLower : ∀ π, 0 ≤ test π) (hUpper : ∀ π, test π ≤ 1) :
    let Seeds := (i : Fin k) → Qubits (size i*(2*size i+bits))
    let Perms := (i : Fin k) → Equiv.Perm (Fin (size i))
    |(Fintype.card Seeds : ℝ)⁻¹ * (∑ seed : Seeds, test (fun i => decodePriorityCoin (size i) bits (seed i))) -
      (Fintype.card Perms : ℝ)⁻¹ * (∑ π : Perms, test π)| ≤ (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Seeds Perms
  let μ (i : Fin k) := cvqcPrivate17_priorityCoinLaw (size i) bits
  let ν (i : Fin k) := cvqcPrivate17_uniformPriorityCoin (size i)
  have hReal := cvqcPrivate17_uniform_dependent_map_expectation (fun i : Fin k => Qubits (size i*(2*size i+bits)))
    (fun i => Equiv.Perm (Fin (size i))) (fun i => decodePriorityCoin (size i) bits) test
  change (Fintype.card Seeds : ℝ)⁻¹*(∑ seed : Seeds, test (fun i => decodePriorityCoin (size i) bits (seed i))) =
    ∑ π : Perms, (∏ i, μ i (π i))*test π at hReal
  have hIdeal : (Fintype.card Perms : ℝ)⁻¹*(∑ π : Perms, test π) = ∑ π : Perms, (∏ i, ν i (π i))*test π := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    change (Fintype.card ((i : Fin k) → Equiv.Perm (Fin (size i))) : ℝ)⁻¹ = ∏ i, ((size i).factorial : ℝ)⁻¹
    rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
    simp only [Fintype.card_perm,Fintype.card_fin]
  rw [hReal,hIdeal]
  have hμ : ∀ i a, 0 ≤ μ i a := fun _ _ => by unfold μ cvqcPrivate17_priorityCoinLaw cvqcPrivate17_priorityCoinFiber; positivity
  have hν : ∀ i a, 0 ≤ ν i a := fun _ _ => by unfold ν cvqcPrivate17_uniformPriorityCoin; positivity
  have hNorm : ∀ (ρ : (i : Fin k) → Equiv.Perm (Fin (size i)) → ℝ),
      (∀ i, ∑ a, ρ i a = 1) → (∑ π : Perms, ∏ i, ρ i (π i)) = 1 := by
    intro ρ hρ
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hρ i
  refine (expectation_error_le _ _ test (hNorm μ (fun i => cvqcPrivate17_priorityCoinLaw_sum (size i) bits))
    (hNorm ν (fun i => cvqcPrivate17_uniformPriorityCoin_sum (size i))) hLower hUpper).trans ?_
  refine (finiteTvDist_dependentProduct_le k _ μ ν hμ hν (fun i => cvqcPrivate17_priorityCoinLaw_sum (size i) bits)
    (fun i => cvqcPrivate17_uniformPriorityCoin_sum (size i))).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ((2 : ℝ)^bits)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      have h := (priorityShuffleFromTape_tv_le (size i) (2*size i+bits)).trans (priorityTapeWidth_error (size i) bits)
      let emit := decodePriorityCoin (size i) bits
      let τ (π : Equiv.Perm (Fin (size i))) := @Fintype.card {a // emit a = π}
        (@Subtype.fintype _ _ (fun a => Fintype.decidableEqEquivFintype (emit a) π) _)
      have hLaw : cvqcPrivate17_priorityCoinLaw (size i) bits = fun π => (τ π : ℝ)/Fintype.card (Qubits (size i*(2*size i+bits))) := by
        funext π
        change cvqcPrivate17_priorityCoinFiber emit π = _
        rw [cvqcPrivate17_priorityCoinFiber_eq_card]
        congr 1
        let f₀ : Fintype {a // emit a = π} := @Subtype.fintype _ _ (fun a => Classical.propDecidable (emit a = π)) _
        let f₁ : Fintype {a // emit a = π} := @Subtype.fintype _ _ (fun a => Fintype.decidableEqEquivFintype (emit a) π) _
        exact congrArg (fun n : ℕ => (n : ℝ)) (@Fintype.card_congr _ _ f₀ f₁ (Equiv.refl _))
      change finiteTvDist (cvqcPrivate17_priorityCoinLaw (size i) bits) (fun _ => ((size i).factorial : ℝ)⁻¹) ≤ _
      rw [hLaw]
      simpa only [τ,emit,decodePriorityCoin,one_div] using h
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Uniform independent coins that are already sampled exactly can be
used together with the rounded priority arrays at the same error cost. -/
theorem priorityCoinArray_withPrivateCoins_le {E : Type*} [Fintype E] [Nonempty E]
    (k : ℕ) (size : Fin k → ℕ) (bits : ℕ)
    (test : E → ((i : Fin k) → Equiv.Perm (Fin (size i))) → ℝ)
    (hLower : ∀ e π, 0 ≤ test e π) (hUpper : ∀ e π, test e π ≤ 1) :
    let Seeds := (i : Fin k) → Qubits (size i*(2*size i+bits))
    let Perms := (i : Fin k) → Equiv.Perm (Fin (size i))
    |(Fintype.card (E × Seeds) : ℝ)⁻¹ * (∑ z : E × Seeds, test z.1 (fun i => decodePriorityCoin (size i) bits (z.2 i))) -
      (Fintype.card (E × Perms) : ℝ)⁻¹ * (∑ z : E × Perms, test z.1 z.2)| ≤ (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Seeds Perms
  let p (e : E) := (Fintype.card Seeds : ℝ)⁻¹ * ∑ seed : Seeds, test e (fun i => decodePriorityCoin (size i) bits (seed i))
  let q (e : E) := (Fintype.card Perms : ℝ)⁻¹ * ∑ π : Perms, test e π
  let w := (Fintype.card E : ℝ)⁻¹
  have hAverage {X : Type} [Fintype X] (f : E → X → ℝ) :
      (Fintype.card (E × X) : ℝ)⁻¹*(∑ z : E × X, f z.1 z.2) =
        w*∑ e, (Fintype.card X : ℝ)⁻¹*∑ t, f e t := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,← Finset.mul_sum]
    unfold w
    ring
  rw [hAverage (fun e (seed : Seeds) => test e (fun i => decodePriorityCoin (size i) bits (seed i))),
    hAverage (fun e (π : Perms) => test e π)]
  change |w*(∑ e, p e)-w*(∑ e, q e)| ≤ _
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ w)]
  calc
    _ ≤ w*∑ e, |p e-q e| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ w*∑ _ : E, (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
      exact priorityCoinArray_expectation_le k size bits (test e) (hLower e) (hUpper e)
    _ = _ := by
      have hE : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card E ≠ 0)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,w,inv_mul_cancel_left₀ hE]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPriorityTapeExactRanks


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

noncomputable section

/-- Keep the original distinct priority values and assign them the desired
ranks. On a collision use the canonical representative of those ranks. -/
def priorityTapeExactRanks (n bits : ℕ) (seed : Qubits (n*(2*n+bits))) (π : Equiv.Perm (Fin n)) :
    Qubits (n*(2*n+bits)) :=
  let e := priorityTapeEquiv n (2*n+bits)
  let a := e seed
  if Function.Injective a then e.symm (a ∘ (π.trans (priorityOrder a).symm)) else encodePriorityCoin n bits π

@[simp] theorem decodePriorityCoin_exactRanks (n bits : ℕ) (seed : Qubits (n*(2*n+bits)))
    (π : Equiv.Perm (Fin n)) : decodePriorityCoin n bits (priorityTapeExactRanks n bits seed π) = π := by
  let e := priorityTapeEquiv n (2*n+bits)
  let a := e seed
  by_cases h : Function.Injective a
  · have hTape : priorityTapeExactRanks n bits seed π = e.symm (a ∘ (π.trans (priorityOrder a).symm)) := by
      exact if_pos h
    rw [hTape]
    change priorityOrder (e (e.symm (a ∘ (π.trans (priorityOrder a).symm)))) = _
    rw [Equiv.apply_symm_apply,priorityOrder_precomp h,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]
  · have hTape : priorityTapeExactRanks n bits seed π = encodePriorityCoin n bits π := if_neg h
    rw [hTape,decodePriorityCoin_encode]

private def cvqcPrivate18_reorderPriorityTape (n bits : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Qubits (n*(2*n+bits))) :=
  let e := priorityTapeEquiv n (2*n+bits)
  (e.trans (Equiv.arrowCongr σ.symm (Equiv.refl _))).trans e.symm

private theorem cvqcPrivate18_priorityTapeExactRanks_eq_reordered (n bits : ℕ) (seed : Qubits (n*(2*n+bits)))
    (σ : Equiv.Perm (Fin n)) (h : Function.Injective (priorityTapeEquiv n (2*n+bits) seed)) :
    priorityTapeExactRanks n bits seed (σ.trans (decodePriorityCoin n bits seed)) = cvqcPrivate18_reorderPriorityTape n bits σ seed := by
  let e := priorityTapeEquiv n (2*n+bits)
  let a := e seed
  have hTape : priorityTapeExactRanks n bits seed (σ.trans (decodePriorityCoin n bits seed)) =
      e.symm (a ∘ ((σ.trans (priorityOrder a)).trans (priorityOrder a).symm)) := if_pos h
  rw [hTape,Equiv.trans_assoc,Equiv.self_trans_symm,Equiv.trans_refl]
  rfl

private theorem cvqcPrivate18_uniformTapeCoupling {Tape Perm : Type*} [Fintype Tape] [Fintype Perm] [Nonempty Perm]
    (test : Tape → ℝ) (bad : Tape → ℝ) (replace : Tape → Perm → Tape)
    (reorder : Perm → Equiv.Perm Tape) (shift : Tape → Equiv.Perm Perm)
    (hError : ∀ w σ, |test (reorder σ w)-test (replace w (shift w σ))| ≤ bad w) :
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w, test w) - (Fintype.card Tape : ℝ)⁻¹ *
      ∑ w, (Fintype.card Perm : ℝ)⁻¹ * ∑ π, test (replace w π)| ≤ (Fintype.card Tape : ℝ)⁻¹ * ∑ w, bad w := by
  let α := (Fintype.card Tape : ℝ)⁻¹
  let β := (Fintype.card Perm : ℝ)⁻¹
  let X (w : Tape) (σ : Perm) := test (reorder σ w)
  let Y (w : Tape) (σ : Perm) := test (replace w (shift w σ))
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hβNorm : β * (Fintype.card Perm : ℝ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Perm ≠ 0))
  have hX (σ : Perm) : (∑ w, X w σ) = ∑ w : Tape, test w := Equiv.sum_comp (reorder σ) test
  have hActual : (∑ w : Tape, test w) = ∑ w, β * ∑ σ : Perm, X w σ := by
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp only [hX,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hβNorm,one_mul]
  have hExact (w : Tape) : (∑ σ : Perm, Y w σ) = ∑ π : Perm, test (replace w π) :=
    Equiv.sum_comp (shift w) (fun π => test (replace w π))
  have hAverage (w : Tape) : |β * (∑ σ, X w σ) - β * ∑ σ, Y w σ| ≤ bad w := by
    rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hβ]
    calc
      _ ≤ β * ∑ σ, |X w σ-Y w σ| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hβ
      _ ≤ β * ∑ _ : Perm, bad w := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hError w σ)) hβ
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hβNorm,one_mul]
  change |α * (∑ w : Tape, test w) - α * ∑ w : Tape, β * ∑ π : Perm, test (replace w π)| ≤ _
  rw [hActual,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hα]
  simp only [← hExact]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hα).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hAverage w) hα)

private def cvqcPrivate18_shiftPriorityPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  ⟨(·.trans τ),(·.trans τ.symm),by intro σ; simp [Equiv.trans_assoc],by intro π; simp [Equiv.trans_assoc]⟩

private def cvqcPrivate18_priorityTapeCollisionFlag (n bits : ℕ) (w : Qubits (n*(2*n+bits))) : ℝ :=
  if ¬Function.Injective (priorityTapeEquiv n (2*n+bits) w) then 1 else 0

private theorem cvqcPrivate18_priorityTapeCollisionFlag_nonneg (n bits : ℕ) (w : Qubits (n*(2*n+bits))) :
    0 ≤ cvqcPrivate18_priorityTapeCollisionFlag n bits w := by unfold cvqcPrivate18_priorityTapeCollisionFlag; positivity

private theorem cvqcPrivate18_priorityTapeCollisionFlag_average_le (n bits : ℕ) :
    (Fintype.card (Qubits (n*(2*n+bits))) : ℝ)⁻¹ * ∑ w, cvqcPrivate18_priorityTapeCollisionFlag n bits w ≤ ((2 : ℝ)^bits)⁻¹ := by
  let e := priorityTapeEquiv n (2*n+bits)
  have hCollision : (Fintype.card (Qubits (n*(2*n+bits))) : ℝ)⁻¹ * ∑ w, cvqcPrivate18_priorityTapeCollisionFlag n bits w =
      priorityCollision (Fin (2^(2*n+bits))) n := by
    rw [show (∑ w, cvqcPrivate18_priorityTapeCollisionFlag n bits w) =
      ∑ a : Fin n → Fin (2^(2*n+bits)), if ¬Function.Injective a then (1 : ℝ) else 0 from
      Equiv.sum_comp e (fun a : Fin n → Fin (2^(2*n+bits)) => if ¬Function.Injective a then (1 : ℝ) else 0)]
    unfold priorityCollision
    rw [Fintype.card_congr e]
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_comm,one_mul]
  rw [hCollision]
  refine (priorityCollision_le (α := Fin (2^(2*n+bits))) (n := n)).trans ?_
  simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using priorityTapeWidth_error n bits

private theorem cvqcPrivate18_uniformTapeProduct_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (test : A → ℝ) :
    (Fintype.card (A × B) : ℝ)⁻¹ * (∑ w : A × B, test w.1) = (Fintype.card A : ℝ)⁻¹ * ∑ w : A, test w := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,mul_inv_rev]
  calc
    _ = (Fintype.card A : ℝ)⁻¹ * ((Fintype.card B : ℝ)⁻¹ * (Fintype.card B : ℝ)) * ∑ w : A, test w := by ring
    _ = _ := by rw [inv_mul_cancel₀ hB,mul_one]


/-- Replace the literal tape ranks by an independent uniform permutation.
For a bounded experiment on the entire original word, the only error is
the chance of a priority collision. No assumption about the experiment's
dependence on unused priority bits is needed. -/
theorem priorityTapeExactRanks_expectation_le (n bits : ℕ)
    (test : Qubits (n*(2*n+bits)) → ℝ) (hLower : ∀ w, 0 ≤ test w) (hUpper : ∀ w, test w ≤ 1) :
    let Tape := Qubits (n*(2*n+bits))
    let Perm := Equiv.Perm (Fin n)
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, test w) -
      (Fintype.card Tape : ℝ)⁻¹ * ∑ w : Tape, (Fintype.card Perm : ℝ)⁻¹ *
        ∑ π : Perm, test (priorityTapeExactRanks n bits w π)| ≤ ((2 : ℝ)^bits)⁻¹ := by
  intro Tape Perm
  refine (cvqcPrivate18_uniformTapeCoupling test (cvqcPrivate18_priorityTapeCollisionFlag n bits) (priorityTapeExactRanks n bits)
    (cvqcPrivate18_reorderPriorityTape n bits) (fun w => cvqcPrivate18_shiftPriorityPerm (decodePriorityCoin n bits w)) ?_).trans
    (cvqcPrivate18_priorityTapeCollisionFlag_average_le n bits)
  intro w σ
  by_cases h : Function.Injective (priorityTapeEquiv n (2*n+bits) w)
  · rw [show priorityTapeExactRanks n bits w (cvqcPrivate18_shiftPriorityPerm (decodePriorityCoin n bits w) σ) =
      cvqcPrivate18_reorderPriorityTape n bits σ w from cvqcPrivate18_priorityTapeExactRanks_eq_reordered n bits w σ h,sub_self,abs_zero]
    exact cvqcPrivate18_priorityTapeCollisionFlag_nonneg n bits w
  · rw [show cvqcPrivate18_priorityTapeCollisionFlag n bits w = 1 from if_pos h,abs_le]
    have hx₀ := hLower (cvqcPrivate18_reorderPriorityTape n bits σ w)
    have hx₁ := hUpper (cvqcPrivate18_reorderPriorityTape n bits σ w)
    have hy₀ := hLower (priorityTapeExactRanks n bits w (cvqcPrivate18_shiftPriorityPerm (decodePriorityCoin n bits w) σ))
    have hy₁ := hUpper (priorityTapeExactRanks n bits w (cvqcPrivate18_shiftPriorityPerm (decodePriorityCoin n bits w) σ))
    exact ⟨by linarith only [hx₀,hy₁],by linarith only [hx₁,hy₀]⟩

/-- Independently assign exact uniform ranks to every priority word while
retaining the entire original private tape as input to the test. -/
theorem priorityTapeArrayExactRanks_expectation_le {E : Type*} [Fintype E] [Nonempty E]
    (k : ℕ) (size : Fin k → ℕ) (bits : ℕ)
    (test : E × ((i : Fin k) → Qubits (size i*(2*size i+bits))) → ℝ)
    (hLower : ∀ w, 0 ≤ test w) (hUpper : ∀ w, test w ≤ 1) :
    let Tape := E × ((i : Fin k) → Qubits (size i*(2*size i+bits)))
    let Perm := (i : Fin k) → Equiv.Perm (Fin (size i))
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, test w) - (Fintype.card Tape : ℝ)⁻¹ *
      ∑ w : Tape, (Fintype.card Perm : ℝ)⁻¹ * ∑ π : Perm,
        test (w.1,fun i => priorityTapeExactRanks (size i) bits (w.2 i) (π i))| ≤ (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Tape Perm
  let Width (i : Fin k) := Qubits (size i*(2*size i+bits))
  let replace (w : Tape) (π : Perm) : Tape := (w.1,fun i => priorityTapeExactRanks (size i) bits (w.2 i) (π i))
  let reorder (σ : Perm) : Equiv.Perm Tape := (Equiv.refl E).prodCongr
    (Equiv.piCongrRight fun i => cvqcPrivate18_reorderPriorityTape (size i) bits (σ i))
  let shift (w : Tape) : Equiv.Perm Perm := Equiv.piCongrRight fun i => cvqcPrivate18_shiftPriorityPerm (decodePriorityCoin (size i) bits (w.2 i))
  let flag (w : Tape) (i : Fin k) := cvqcPrivate18_priorityTapeCollisionFlag (size i) bits (w.2 i)
  let bad (w : Tape) := ∑ i, flag w i
  have hError (w : Tape) (σ : Perm) : |test (reorder σ w)-test (replace w (shift w σ))| ≤ bad w := by
    by_cases h : ∀ i, Function.Injective (priorityTapeEquiv (size i) (2*size i+bits) (w.2 i))
    · have hw : replace w (shift w σ) = reorder σ w := by
        apply Prod.ext
        · rfl
        · funext i
          exact cvqcPrivate18_priorityTapeExactRanks_eq_reordered (size i) bits (w.2 i) (σ i) (h i)
      rw [hw,sub_self,abs_zero]
      exact Finset.sum_nonneg fun i _ => cvqcPrivate18_priorityTapeCollisionFlag_nonneg (size i) bits (w.2 i)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hOne : 1 ≤ bad w := by
        have hf : flag w i = 1 := if_pos hi
        rw [← hf]
        exact Finset.single_le_sum (f := flag w) (fun j _ => cvqcPrivate18_priorityTapeCollisionFlag_nonneg (size j) bits (w.2 j)) (Finset.mem_univ i)
      refine (abs_le.mpr ⟨?_,?_⟩).trans hOne
      · linarith only [hLower (reorder σ w),hUpper (replace w (shift w σ))]
      · linarith only [hUpper (reorder σ w),hLower (replace w (shift w σ))]
  refine (cvqcPrivate18_uniformTapeCoupling test bad replace reorder shift hError).trans ?_
  have hMarginal (i : Fin k) :
      (Fintype.card Tape : ℝ)⁻¹ * ∑ w, flag w i ≤ ((2 : ℝ)^bits)⁻¹ := by
    let Other := E × ((j : {j : Fin k // j ≠ i}) → Width j)
    let e : Tape ≃ Width i × Other :=
      ((Equiv.refl E).prodCongr (Equiv.piSplitAt i Width)).trans
        ⟨fun (a,b,c) => (b,a,c),fun (b,a,c) => (a,b,c),fun _ => rfl,fun _ => rfl⟩
    have hSum : (∑ w : Tape, cvqcPrivate18_priorityTapeCollisionFlag (size i) bits (w.2 i)) =
        ∑ z : Width i × Other, cvqcPrivate18_priorityTapeCollisionFlag (size i) bits z.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    change (Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, cvqcPrivate18_priorityTapeCollisionFlag (size i) bits (w.2 i)) ≤ _
    rw [Fintype.card_congr e,hSum]
    rw [cvqcPrivate18_uniformTapeProduct_fst]
    exact cvqcPrivate18_priorityTapeCollisionFlag_average_le (size i) bits
  change (Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, ∑ i, flag w i) ≤ _
  rw [Finset.sum_comm,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin k, ((2 : ℝ)^bits)⁻¹ := Finset.sum_le_sum fun i _ => hMarginal i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end

end QSampVerif

end


