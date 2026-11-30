-- Prove2me | Definitions.hex_06.hex_1d.Def_QMAPerfectCompleteness_Proof_CertificateHadamardCoordinates
-- name    : QMAPerfectCompleteness_Proof_CertificateHadamardCoordinates
-- status  : Definition
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:07:52.158201+00:00
-- url     : https://prove2.me/theorems/061d06c6-e7b3-4316-9c01-87820401dd15
-- title:
--   Index Hadamards with certificate-dependent workspace
-- statement:
--   Places an operator on the logical index register while acting identically on the body and certificate registers. It also defines the corresponding physical placement and the literal paired-Hadamard gate list, allowing the uniform index superposition to be created and reversed without changing prepared certificate arithmetic.
-- source:
--   Auxiliary formalization source for ~/research/qma1z/main.tex: commit bbe19efbde567e5c8f7fe21655fd0c4da3573e4d, Solutions/CertificateHadamardCoordinates.lean, lines 11–77.

/- Generated from Solutions.CertificateHadamardCoordinates by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Init.Data.BitVec.Bitblast
import Definitions.hex_7f.hex_70.Def_QMAPerfectCompleteness_Main_BlockEncoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_5e.hex_f2.Def_QMAPerfectCompleteness_Proof_BlockCompiler
import Definitions.hex_e4.hex_e8.Def_QMAPerfectCompleteness_Proof_BlockCoordinates
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_BlockVerifierCoordinates
import Definitions.hex_d6.hex_cf.Def_QMAPerfectCompleteness_Proof_CertificateCoordinates
import Definitions.hex_8d.hex_50.Def_QMAPerfectCompleteness_Proof_CertificateMixture
import Definitions.hex_8c.hex_7f.Def_QMAPerfectCompleteness_Proof_CertificateVerifierCoordinates
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_73.hex_42.Def_QMAPerfectCompleteness_Proof_ClockCircuits
import Definitions.hex_e2.hex_59.Def_QMAPerfectCompleteness_Proof_CoherentCertificate
import Definitions.hex_18.hex_3b.Def_QMAPerfectCompleteness_Proof_ComparisonCircuits
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_56.hex_11.Def_QMAPerfectCompleteness_Proof_Dyadic
import Definitions.hex_ed.hex_77.Def_QMAPerfectCompleteness_Proof_EqualityCircuits
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_81.hex_c1.Def_QMAPerfectCompleteness_Proof_IndexHadamards
import Definitions.hex_09.hex_a7.Def_QMAPerfectCompleteness_Proof_PointwiseSetup
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_bb.hex_c9.Def_QMAPerfectCompleteness_Proof_VerifierAnalysis

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.Certificate
end QMAPerfectCompleteness.Main.Certificate
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Main.CoordinateFibers
end QMAPerfectCompleteness.Main.CoordinateFibers
namespace QMAPerfectCompleteness.Main.BlockComposition
end QMAPerfectCompleteness.Main.BlockComposition
namespace QMAPerfectCompleteness.Main.BlockHadamardCoordinates
end QMAPerfectCompleteness.Main.BlockHadamardCoordinates



/-! The index Hadamards preserve certificate-dependent arithmetic workspace. -/
open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Main.CertificateHadamardCoordinates
open BlockCircuit BlockCoordinates CertificateCoordinates CertificateVerifierCoordinates ReversibleGadgets

def indexEmbedding (V : Verifier gatesG2) (w : ℕ) :
    Fin (indexQubits V) ↪ Fin (bodyWires V+w) :=
  ⟨indexWire,by intro i j h; exact Fin.ext (congrArg (fun z : Fin (bodyWires V+w) => z.val) h)⟩



noncomputable def logicalH (V : Verifier gatesG2)
    (H : Matrix (Fin (2^indexQubits V)) (Fin (2^indexQubits V)) ℂ) :
    Matrix (CoherentCertificate.ComputationReg V) (CoherentCertificate.ComputationReg V) ℂ :=
  (H ⊗ₖ (1 : Matrix V.Body V.Body ℂ)) ⊗ₖ
    (1 : Matrix (CertificateMixture.Claim V) (CertificateMixture.Claim V) ℂ)

noncomputable def physicalH (V : Verifier gatesG2) (w : ℕ)
    (H : Matrix (Fin (2^indexQubits V)) (Fin (2^indexQubits V)) ℂ) :=
  placeMatrix (prefixEmbedding (bodyWires V+w) (claimQubits V))
    (placeMatrix (indexEmbedding V w)
      (H.submatrix (IndexHadamards.bitsEquiv _) (IndexHadamards.bitsEquiv _)))





noncomputable def gates (V : Verifier gatesG2) (w : ℕ) :=
  (IndexHadamards.pairedHadamards (indexEmbedding V w)).map
    (Instr.mapWires (prefixEmbedding (bodyWires V+w) (claimQubits V)))



end QMAPerfectCompleteness.Main.CertificateHadamardCoordinates


