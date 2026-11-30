-- Prove2me | Definitions.hex_02.hex_3b.Def_QMAPerfectCompleteness_Proof_CyclicRecipe
-- name    : QMAPerfectCompleteness_Proof_CyclicRecipe
-- status  : Definition
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:30:46.265551+00:00
-- url     : https://prove2.me/theorems/023b54c9-eeac-4ba3-8e07-83c29e0802dc
-- title:
--   Finite recipe for the coherent verifier
-- statement:
--   Defines one finite, width-parameterized recipe for the complete coherent-certificate circuit. Its bounded loops assemble preparation, validity tests, index selection, history and closing operations, the block circuit and the accepting-output test.
-- source:
--   Formalization auxiliary for ~/research/qma1z/main.tex, Section 3.3, the coherent-certificate verifier and controlled block construction. Original Lean source: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/CyclicRecipe.lean, retained declaration span lines 10–122.

/- Generated from Solutions.CyclicRecipe by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Init.Data.BitVec.Bitblast
import Definitions.hex_7f.hex_70.Def_QMAPerfectCompleteness_Main_BlockEncoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_d6.hex_39.Def_QMAPerfectCompleteness_Proof_BlockClockCoordinates
import Definitions.hex_5e.hex_f2.Def_QMAPerfectCompleteness_Proof_BlockCompiler
import Definitions.hex_e4.hex_e8.Def_QMAPerfectCompleteness_Proof_BlockCoordinates
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_e5.hex_8e.Def_QMAPerfectCompleteness_Proof_BlockImplements
import Definitions.hex_9d.hex_a6.Def_QMAPerfectCompleteness_Proof_BlockLogicalActions
import Definitions.hex_8d.hex_19.Def_QMAPerfectCompleteness_Proof_BlockLogicalSelect
import Definitions.hex_77.hex_ee.Def_QMAPerfectCompleteness_Proof_BlockProgramPlacement
import Definitions.hex_87.hex_b7.Def_QMAPerfectCompleteness_Proof_BlockStateCoordinates
import Definitions.hex_cb.hex_c9.Def_QMAPerfectCompleteness_Proof_BlockTaggedActions
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_BlockVerifierCoordinates
import Definitions.hex_5a.hex_98.Def_QMAPerfectCompleteness_Proof_BooleanCircuits
import Definitions.hex_d1.hex_76.Def_QMAPerfectCompleteness_Proof_BooleanFraming
import Definitions.hex_ce.hex_58.Def_QMAPerfectCompleteness_Proof_CertificateBlockCompilerCorrectness
import Definitions.hex_6c.hex_c6.Def_QMAPerfectCompleteness_Proof_CertificateBlockCorrectness
import Definitions.hex_e7.hex_74.Def_QMAPerfectCompleteness_Proof_CertificateClosingActions
import Definitions.hex_19.hex_4b.Def_QMAPerfectCompleteness_Proof_CertificateClosingCircuit
import Definitions.hex_d6.hex_cf.Def_QMAPerfectCompleteness_Proof_CertificateCoordinates
import Definitions.hex_1c.hex_77.Def_QMAPerfectCompleteness_Proof_CertificateEtaTransport
import Definitions.hex_06.hex_1d.Def_QMAPerfectCompleteness_Proof_CertificateHadamardCoordinates
import Definitions.hex_59.hex_44.Def_QMAPerfectCompleteness_Proof_CertificateHistoryCoordinates
import Definitions.hex_3f.hex_22.Def_QMAPerfectCompleteness_Proof_CertificateHistoryPrograms
import Definitions.hex_7d.hex_8f.Def_QMAPerfectCompleteness_Proof_CertificateInitialization
import Definitions.hex_bc.hex_b3.Def_QMAPerfectCompleteness_Proof_CertificateLogicalSelect
import Definitions.hex_1f.hex_32.Def_QMAPerfectCompleteness_Proof_CertificateMasterHistory
import Definitions.hex_5a.hex_79.Def_QMAPerfectCompleteness_Proof_CertificateMasterLayout
import Definitions.hex_ea.hex_e7.Def_QMAPerfectCompleteness_Proof_CertificateMasterReadout
import Definitions.hex_8d.hex_50.Def_QMAPerfectCompleteness_Proof_CertificateMixture
import Definitions.hex_25.hex_35.Def_QMAPerfectCompleteness_Proof_CertificateOldPrograms
import Definitions.hex_8e.hex_c1.Def_QMAPerfectCompleteness_Proof_CertificatePostCorrectness
import Definitions.hex_0f.hex_f4.Def_QMAPerfectCompleteness_Proof_CertificatePreparation
import Definitions.hex_d2.hex_bd.Def_QMAPerfectCompleteness_Proof_CertificateQuantumTransports
import Definitions.hex_d3.hex_8b.Def_QMAPerfectCompleteness_Proof_CertificateRangeCircuit
import Definitions.hex_dc.hex_95.Def_QMAPerfectCompleteness_Proof_CertificateReadout
import Definitions.hex_2f.hex_0c.Def_QMAPerfectCompleteness_Proof_CertificateStageActions
import Definitions.hex_9e.hex_78.Def_QMAPerfectCompleteness_Proof_CertificateThresholdLayout
import Definitions.hex_dd.hex_76.Def_QMAPerfectCompleteness_Proof_CertificateValidity
import Definitions.hex_22.hex_af.Def_QMAPerfectCompleteness_Proof_CertificateValidityCircuit
import Definitions.hex_c8.hex_97.Def_QMAPerfectCompleteness_Proof_CertificateValidityPreparation
import Definitions.hex_8c.hex_7f.Def_QMAPerfectCompleteness_Proof_CertificateVerifierCoordinates
import Definitions.hex_7b.hex_9b.Def_QMAPerfectCompleteness_Proof_CertificateVerifierLayout
import Definitions.hex_be.hex_7c.Def_QMAPerfectCompleteness_Proof_CircuitRecipe
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_73.hex_42.Def_QMAPerfectCompleteness_Proof_ClockCircuits
import Definitions.hex_a1.hex_47.Def_QMAPerfectCompleteness_Proof_CoherentAcceptance
import Definitions.hex_e2.hex_59.Def_QMAPerfectCompleteness_Proof_CoherentCertificate
import Definitions.hex_51.hex_3f.Def_QMAPerfectCompleteness_Proof_CoherentReadout
import Definitions.hex_18.hex_3b.Def_QMAPerfectCompleteness_Proof_ComparisonCircuits
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_6c.hex_87.Def_QMAPerfectCompleteness_Proof_CyclicRawCompiler
import Definitions.hex_8a.hex_74.Def_QMAPerfectCompleteness_Proof_CyclicRawLayout
import Definitions.hex_23.hex_8a.Def_QMAPerfectCompleteness_Proof_CyclicVerifier
import Definitions.hex_56.hex_11.Def_QMAPerfectCompleteness_Proof_Dyadic
import Definitions.hex_e9.hex_8d.Def_QMAPerfectCompleteness_Proof_DynamicBlockCompiler
import Definitions.hex_b9.hex_5f.Def_QMAPerfectCompleteness_Proof_DynamicRangeLayout
import Definitions.hex_ed.hex_77.Def_QMAPerfectCompleteness_Proof_EqualityCircuits
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_81.hex_c1.Def_QMAPerfectCompleteness_Proof_IndexHadamards
import Definitions.hex_09.hex_a7.Def_QMAPerfectCompleteness_Proof_PointwiseSetup
import Definitions.hex_10.hex_31.Def_QMAPerfectCompleteness_Proof_PolyTimeComposition
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_RawArithmeticGadgets
import Definitions.hex_cc.hex_1b.Def_QMAPerfectCompleteness_Proof_RawCertificateGadgets
import Definitions.hex_59.hex_ec.Def_QMAPerfectCompleteness_Proof_RawCircuitEncoding
import Definitions.hex_3a.hex_47.Def_QMAPerfectCompleteness_Proof_RawControlGadgets
import Definitions.hex_e1.hex_7a.Def_QMAPerfectCompleteness_Proof_RawG2Gadgets
import Definitions.hex_80.hex_d0.Def_QMAPerfectCompleteness_Proof_RawThresholdGadgets
import Definitions.hex_b5.hex_2b.Def_QMAPerfectCompleteness_Proof_RecipeGadgets
import Definitions.hex_fe.hex_51.Def_QMAPerfectCompleteness_Proof_RecipeNormalization
import Definitions.hex_d8.hex_f4.Def_QMAPerfectCompleteness_Proof_RegisterCopies
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_93.hex_af.Def_QMAPerfectCompleteness_Proof_ThresholdLayout
import Definitions.hex_62.hex_63.Def_QMAPerfectCompleteness_Proof_ThresholdPreparation
import Definitions.hex_67.hex_5f.Def_QMAPerfectCompleteness_Proof_VariableAddition
import Definitions.hex_eb.hex_45.Def_QMAPerfectCompleteness_Proof_VariableComparison
import Definitions.hex_33.hex_82.Def_QMAPerfectCompleteness_Proof_VariableEquality
import Definitions.hex_21.hex_cd.Def_QMAPerfectCompleteness_Proof_VariableHistoryEquality
import Definitions.hex_bb.hex_c9.Def_QMAPerfectCompleteness_Proof_VerifierAnalysis
import Definitions.hex_af.hex_fb.Def_QMAPerfectCompleteness_Proof_VerifierEncoding

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.Certificate
end QMAPerfectCompleteness.Main.Certificate
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Main.BlockComposition
end QMAPerfectCompleteness.Main.BlockComposition
namespace QMAPerfectCompleteness.Main.BlockTransport
end QMAPerfectCompleteness.Main.BlockTransport
namespace QMAPerfectCompleteness.Main.BlockHistoryCoordinates
end QMAPerfectCompleteness.Main.BlockHistoryCoordinates
namespace QMAPerfectCompleteness.Main.BlockHadamardCoordinates
end QMAPerfectCompleteness.Main.BlockHadamardCoordinates
namespace QMAPerfectCompleteness.Main.CoordinateFibers
end QMAPerfectCompleteness.Main.CoordinateFibers
namespace QMAPerfectCompleteness.Main.CertificateClaimBits
end QMAPerfectCompleteness.Main.CertificateClaimBits
namespace QMAPerfectCompleteness.Main.CertificateReadoutEffect
end QMAPerfectCompleteness.Main.CertificateReadoutEffect
namespace QMAPerfectCompleteness.Main.CertificateVerifierEffect
end QMAPerfectCompleteness.Main.CertificateVerifierEffect



/-! A single finite circuit-generator program for the literal coherent-certificate verifier.
Every loop is bounded by a register width; validity thresholds are produced as bit patterns. -/
namespace QMAPerfectCompleteness.Main.CyclicRecipe
open CircuitRecipe
open CircuitRecipe.Gadgets

abbrev m : Expr := .param .proof
abbrev a : Expr := .param .ancilla
abbrev out : Expr := .param .output
abbrev c : Expr := .param .clock
abbrev k : Expr := .param .index
abbrev r : Expr := k+2
abbrev oldWork : Expr := k+c+m+15
abbrev prepWork : Expr := .scale 6 r+(k+3)+1
abbrev readoutWork : Expr := k+a+2
abbrev work : Expr := oldWork+prepWork+2+6+readoutWork+2
abbrev body : Expr := k+c+(m+a)+1
abbrev claim : Expr := m+(k+k)
abbrev proof : Expr := (c+m)+claim
abbrev ancilla : Expr := k+(a+1+work)

def clock : Expr := k+.addr
def verifier : Expr := k+c+.addr
def flag : Expr := k+c+(m+a)
def tag (j : ℕ) : Expr := body+.lit j
def scratch : Expr := body+(11+.addr)
def word (d : ℕ) : Expr := body+oldWork+(.scale d r+.addr)
def carry : Expr := body+(oldWork+.scale 6 r)+.addr
def temp : Expr := body+(oldWork+.scale 6 r+(k+3))
def pad : Expr := body+(oldWork+prepWork)+.addr
def validTag (j : ℕ) : Expr := body+(oldWork+prepWork+2)+.lit j
def readoutFlag : Expr := body+(oldWork+prepWork+2+6)+.addr
def readoutZero : Expr := body+(oldWork+prepWork+8+readoutWork)
def readoutOutput : Expr := body+(oldWork+prepWork+9+readoutWork)
def certZ : Expr := body+work+.addr
def cert (s : ℕ) : Expr := body+work+m+(.scale s k+.addr)
def paddedIndex : Expr := .ifLt .addr k .addr (pad.plug (.addr-k))
def zeroControl : Expr := .ifLt .addr k .addr (k+c+m+(.addr-k))
def incControl : Expr := .ifLt .addr 1 (tag 5) (clock.plug (.addr-1))

def permute : Expr :=
  .ifLt .addr k (proof+.addr)
    (.ifLt .addr (k+(c+m)) (.addr-k)
      (.ifLt .addr (k+(c+m)+(a+1+work)) (proof+k+(.addr-(k+(c+m))))
        ((c+m)+(.addr-(k+(c+m)+(a+1+work))))))



def copies : Recipe := .forUp (.scale 4 k)
  (.ifLt (.bound 0) k.lift
    (cn ((cert 0).lift.plug (.bound 0)) ((word 0).lift.plug (.bound 0)))
    (.ifLt (.bound 0) (.scale 2 k.lift)
      (cn ((cert 0).lift.plug (.bound 0-k.lift)) ((word 1).lift.plug (.bound 0-k.lift+1)))
      (.ifLt (.bound 0) (.scale 3 k.lift)
        (cn ((cert 1).lift.plug (.bound 0-.scale 2 k.lift))
          ((word 2).lift.plug (.bound 0-.scale 2 k.lift)))
        (cn ((cert 1).lift.plug (.bound 0-.scale 3 k.lift))
          ((word 3).lift.plug (.bound 0-.scale 3 k.lift+1))))))

def threshold : Recipe := copies ++
  addition r (word 0) (word 1) carry (word 4) temp ++
  addition r (word 4) (word 2) carry (word 5) temp

def bitAt (p : Expr) : Expr := .ifLt .addr p 0 (.ifLt p .addr 0 1)
def upperBits : Expr := .ifLt .addr 1 1 (bitAt (k-2))

def criteria : Recipe :=
  compareBits r (word 0) carry (bitAt 0) (validTag 0) ++ x (validTag 0) ++
  compareBits r (word 2) carry (bitAt 0) (validTag 1) ++ x (validTag 1) ++
  compareBits r (word 0) carry (bitAt (k-3)) (validTag 2) ++ x (validTag 2) ++
  compareBits r (word 0) carry upperBits (validTag 3) ++
  comparator r (word 0) (word 3) carry temp (validTag 4) ++ x (validTag 4)

def validity : Recipe := criteria ++
  multiX 5 (body+(oldWork+prepWork+2)+.addr) carry (validTag 5)

def preparation : Recipe := threshold ++ validity

def andNot (a b c : Expr) : Recipe := x a ++ conj a b c ++ x a

def range : Recipe :=
  comparator r paddedIndex (word 0) carry temp (tag 0) ++
  comparator r paddedIndex (word 4) carry temp (tag 1) ++
  comparator r paddedIndex (word 5) carry temp (tag 2) ++
  andNot (tag 0) (tag 1) (tag 3) ++ andNot (tag 1) (tag 2) (tag 4) ++
  andNot (tag 0) (tag 2) (tag 5)

def indexH : Recipe := pairedH k .addr

def clockBelow : Recipe := compareBits c clock scratch 1 (tag 6)
def tripleFlag : Recipe :=
  tof (tag 3) (tag 6) (tag 10) ++ tof (tag 10) (verifier.plug out) flag ++
  tof (tag 3) (tag 6) (tag 10)
def mid : Recipe := useUncompute clockBelow tripleFlag

def proofEquality : Recipe := equality m verifier certZ scratch (tag 10) (tag 8)
def lastClock : Recipe := patternX c clock scratch 1 (tag 6)
def history : Recipe := proofEquality ++ lastClock ++ tof (tag 8) (tag 6) (tag 7) ++
  lastClock.reverse ++ proofEquality.reverse

def closing : Recipe := useUncompute history (tof (tag 4) (tag 7) flag)
def post : Recipe := cn (tag 0) flag ++ closing ++ increment c incControl scratch ++
  hh (tag 5) (tag 9) ++ x (tag 5) ++ hh (tag 5) (tag 9)

def block : Recipe := indexH ++
  (range ++ .source false verifier ++ mid ++ .source true verifier ++ post ++ range.reverse) ++ indexH

def zeroTest : Recipe := patternX (k+(a+1)) zeroControl readoutFlag 0 readoutZero
def readout : Recipe := useUncompute zeroTest
  (x readoutZero ++ conj (validTag 5) readoutZero readoutOutput ++ x readoutZero)

def physical : Recipe := x flag ++ preparation ++ block ++ readout

def program : CircuitRecipe.Circuit :=
  ⟨proof,ancilla,permute.plug readoutOutput,.mapWires permute physical⟩

def compileRaw (V : RawEncoding.Circuit) : RawEncoding.Circuit :=
  program.eval (CyclicRaw.ofRaw V).env V.gates

end QMAPerfectCompleteness.Main.CyclicRecipe


