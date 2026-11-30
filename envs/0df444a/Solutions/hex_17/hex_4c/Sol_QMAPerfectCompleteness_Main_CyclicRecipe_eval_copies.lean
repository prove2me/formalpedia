-- Prove2me | solution 1 for QMAPerfectCompleteness.Main.CyclicRecipe.eval_copies
-- status  : ACCEPTED   (prove)
-- author  : @Dorian Rudolph
-- created : 2026-11-14T15:53:12.15143+00:00
-- url     : https://prove2.me/submissions/c3783cae-04a8-405e-b349-fdb9632534f4

/- Generated from Solutions.CyclicRecipePreparation by authoritative Stage-2 skeleton subtraction.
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
import Definitions.hex_5c.hex_0b.Def_QMAPerfectCompleteness_Proof_CyclicRawCorrectness
import Definitions.hex_8a.hex_74.Def_QMAPerfectCompleteness_Proof_CyclicRawLayout
import Definitions.hex_02.hex_3b.Def_QMAPerfectCompleteness_Proof_CyclicRecipe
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

/- Inline helpers retained from Solutions.RecipeGadgets. -/
section


/-! Finite recipes realizing the linear reversible circuit templates. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace QMAPerfectCompleteness.Main.CircuitRecipe

namespace Expr

@[simp] theorem eval_plug (e v : Expr) (env : Environment) (ctx : List ℕ) (w : ℕ) :
    (e.plug v).eval env ctx w=e.eval env ctx (v.eval env ctx w) := by
  induction e <;> simp_all [plug,eval]
end Expr

namespace Gadgets
open RawG2 RawEncoding





@[simp] theorem eval_add (a b : Expr) (env : Environment) (ctx : List ℕ) (w : ℕ) :
    (a+b).eval env ctx w=a.eval env ctx w+b.eval env ctx w := rfl
@[simp] theorem eval_sub (a b : Expr) (env : Environment) (ctx : List ℕ) (w : ℕ) :
    (a-b).eval env ctx w=a.eval env ctx w-b.eval env ctx w := rfl
@[simp] theorem eval_nat (n : ℕ) (env : Environment) (ctx : List ℕ) (w : ℕ) :
    (OfNat.ofNat n : Expr).eval env ctx w=n := rfl






@[simp] theorem eval_cn (a b : Expr) (env : Environment) (ctx : List ℕ) (src) :
    (cn a b).eval env ctx src=[RawG2.cn (a.eval env ctx) (b.eval env ctx)] := rfl




/-- Match the syntactic finite index enumeration with the loop counter enumeration. -/
theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

















































































end Gadgets
end QMAPerfectCompleteness.Main.CircuitRecipe

end

/- Inline helpers retained from Solutions.CyclicRecipeCorrectness. -/
section


/-! Exact realization of the coherent verifier by a finite circuit-generator recipe. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QMAPerfectCompleteness.Main.CyclicRecipe
open CircuitRecipe CircuitRecipe.Gadgets RawEncoding RawG2





@[simp] theorem eval_k (P : CyclicRaw.Meta) (ctx : List ℕ) (w : ℕ) :
    k.eval P.env ctx w=P.k := rfl






















@[simp] theorem eval_word (P : CyclicRaw.Meta) (d : ℕ) (ctx : List ℕ) (w : ℕ) :
    (word d).eval P.env ctx w=P.word d w := rfl
@[simp] theorem eval_cert (P : CyclicRaw.Meta) (d : ℕ) (ctx : List ℕ) (w : ℕ) :
    (cert d).eval P.env ctx w=P.certificate d w := rfl




























end QMAPerfectCompleteness.Main.CyclicRecipe

end



/-! The finite arithmetic prefix recipe matches the proved clean adder circuits. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QMAPerfectCompleteness.Main.CyclicRecipe
end QMAPerfectCompleteness.Main.CyclicRecipe
section
open QMAPerfectCompleteness QMAPerfectCompleteness.Main QMAPerfectCompleteness.Main.CyclicRecipe
open CircuitRecipe CircuitRecipe.Gadgets RawEncoding RawG2

lemma QMAPerfectCompleteness.Main.CyclicRecipe.copyIndex_eq {k : ℕ} (j : Fin (4*k)) (d : Fin 4) (i : Fin k)
    (h : j.val=i.val+k*d.val) : finProdFinEquiv.symm j=(d,i) := by
  apply finProdFinEquiv.injective
  rw [finProdFinEquiv.apply_symm_apply]
  exact Fin.ext h

@[simp] theorem solution (P : CyclicRaw.Meta) (ctx : List ℕ) (src) :
    copies.eval P.env ctx src=RawG2.compile (RawG2.thresholdCopies P.thresholds) := by
  simp only [copies,Recipe.eval,Expr.eval,eval_k,Expr.eval_lift,eval_cn,Expr.eval_plug,
    eval_sub,eval_add,eval_nat,eval_cert,eval_word,List.getElem?_cons_zero,Option.getD_some,
    CyclicRaw.Meta.env]
  rw [←finRange_val,List.flatMap_map]
  unfold RawG2.compile RawG2.thresholdCopies ThresholdPreparation.Layout.copyIndices
  rw [List.map_map,List.map_map]
  conv_rhs => rw [List.map_eq_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j _
  by_cases h0 : j.val<P.k
  · have he := copyIndex_eq j 0 ⟨j.val,h0⟩ (by simp)
    simp only [h0,if_true,Function.comp_def,he]
    rfl
  · by_cases h1 : j.val<2*P.k
    · have hi : j.val-P.k<P.k := by omega
      have he := copyIndex_eq j 1 ⟨j.val-P.k,hi⟩ (by simp; omega)
      simp only [h0,if_false,h1,if_true,Function.comp_def,he]
      norm_num [RawG2.compileCommand,CyclicRaw.Meta.thresholds,ThresholdPreparation.Layout.targetPosition]
    · by_cases h2 : j.val<3*P.k
      · have hi : j.val-2*P.k<P.k := by omega
        have he := copyIndex_eq j 2 ⟨j.val-2*P.k,hi⟩ (by norm_num; omega)
        simp only [h0,if_false,h1,h2,if_true,Function.comp_def,he]
        norm_num [RawG2.compileCommand,CyclicRaw.Meta.thresholds,ThresholdPreparation.Layout.targetPosition]
      · have hi : j.val-3*P.k<P.k := by have := j.isLt; omega
        have he := copyIndex_eq j 3 ⟨j.val-3*P.k,hi⟩ (by norm_num; omega)
        simp only [h0,if_false,h1,h2,Function.comp_def,he]
        norm_num [RawG2.compileCommand,CyclicRaw.Meta.thresholds,ThresholdPreparation.Layout.targetPosition]
