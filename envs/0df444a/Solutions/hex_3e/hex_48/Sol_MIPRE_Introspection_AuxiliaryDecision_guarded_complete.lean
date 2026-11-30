-- Prove2me | solution 1 for MIPRE.Introspection.AuxiliaryDecision.guarded_complete
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T05:20:15.702967+00:00
-- url     : https://prove2.me/submissions/6faa1319-c56b-4044-ad01-5470dc1a1b9a

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/AuxiliaryDecisionCompleteness.lean (solution of MIPRE.Introspection.AuxiliaryDecision.guarded_complete);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_f0.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryLinear
import Definitions.hex_e9.hex_28.Def_MIPRE_Foundations_LowDegree_BinaryElimination
import Definitions.hex_da.hex_b5.Def_MIPRE_Foundations_LowDegree_BinaryBasisProg
import Definitions.hex_45.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryEchelon
import Definitions.hex_44.hex_c2.Def_MIPRE_Foundations_LowDegree_BinaryEchelon_B
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_c6.hex_ba.Def_MIPRE_Foundations_LowDegree_BinarySolve_B
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_d3.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve_B
import Definitions.hex_86.hex_a7.Def_MIPRE_Foundations_LowDegree_BinaryKernel
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_f5.hex_96.Def_MIPRE_Foundations_Cost_FiniteEncoding
import Definitions.hex_5d.hex_aa.Def_MIPRE_Foundations_Cost_FiniteChoice
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_5d.hex_bf.Def_MIPRE_Foundations_Halting_Arith_B
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Definitions.hex_6b.hex_a9.Def_MIPRE_Foundations_CL_DetypingClock
import Definitions.hex_2c.hex_01.Def_MIPRE_Foundations_Pipeline_Introspection
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_aa.hex_28.Def_MIPRE_Foundations_Introspection_ClockArithmetic
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Definitions.hex_30.hex_bf.Def_MIPRE_Foundations_Introspection_DynamicParserSlice
import Definitions.hex_73.hex_f7.Def_MIPRE_Foundations_Introspection_DynamicParser
import Definitions.hex_e7.hex_9c.Def_MIPRE_Foundations_Introspection_SourceCompilerParams
import Definitions.hex_98.hex_8a.Def_MIPRE_Foundations_Introspection_Clock
import Definitions.hex_01.hex_26.Def_MIPRE_Foundations_Introspection_ClockCost
import Definitions.hex_ff.hex_5a.Def_MIPRE_Foundations_Introspection_ClockSimulation
import Definitions.hex_ff.hex_bc.Def_MIPRE_Foundations_Introspection_ClockCompiler
import Definitions.hex_67.hex_12.Def_MIPRE_Foundations_Introspection_ClockSimulationCost
import Definitions.hex_c4.hex_64.Def_MIPRE_Foundations_Introspection_SourceCompilerParamsCost
import Definitions.hex_d4.hex_d4.Def_MIPRE_Foundations_Introspection_SourceCompilerGuard
import Definitions.hex_ee.hex_65.Def_MIPRE_Foundations_Introspection_ParserGuard
import Definitions.hex_b4.hex_28.Def_MIPRE_Foundations_Introspection_SourceCompiler
import Definitions.hex_30.hex_54.Def_MIPRE_Foundations_Introspection_SourceCompilerCost
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_88.hex_10.Def_MIPRE_Foundations_Introspection_AuxiliaryReadProgram
import Definitions.hex_79.hex_5e.Def_MIPRE_Foundations_Introspection_ClockedQueryProgram
import Definitions.hex_10.hex_e5.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingProgram
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_ec.hex_9a.Def_MIPRE_Foundations_Introspection_SourcePadding
import Definitions.hex_78.hex_f8.Def_MIPRE_Foundations_Introspection_AuxiliaryRegisterBits
import Definitions.hex_b9.hex_64.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingCorrect
import Definitions.hex_c9.hex_5f.Def_MIPRE_Foundations_Introspection_ClockedSourceChecks
import Definitions.hex_72.hex_08.Def_MIPRE_Foundations_Introspection_ConditionalNormalizer
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks
import Definitions.hex_c0.hex_ee.Def_MIPRE_Foundations_Introspection_HonestHidingAcceptance
import Definitions.hex_89.hex_84.Def_MIPRE_Foundations_Introspection_HidingMaps
import Definitions.hex_3e.hex_f1.Def_MIPRE_Foundations_Introspection_ConditionalNormalizerIdeal
import Definitions.hex_e7.hex_72.Def_MIPRE_Foundations_Introspection_AdaptivePrefixFactor
import Definitions.hex_f0.hex_9e.Def_MIPRE_Foundations_Introspection_TypedPrefixChain
import Definitions.hex_d4.hex_77.Def_MIPRE_Foundations_Introspection_ReadChainMaps
import Definitions.hex_fc.hex_5c.Def_MIPRE_Foundations_Introspection_AdaptiveResidual
import Definitions.hex_dd.hex_e8.Def_MIPRE_Foundations_Introspection_AuxiliaryPrefixSolve
import Definitions.hex_0a.hex_af.Def_MIPRE_Foundations_Introspection_AuxiliaryMaskProgram
import Definitions.hex_0e.hex_81.Def_MIPRE_Foundations_Introspection_AuxiliaryCanonicalProgram
import Definitions.hex_1c.hex_a5.Def_MIPRE_Foundations_Introspection_AuxiliaryDualProgram
import Definitions.hex_9a.hex_a1.Def_MIPRE_Foundations_Introspection_AuxiliaryDualKernel
import Definitions.hex_21.hex_ec.Def_MIPRE_Foundations_Introspection_AuxiliaryQuotientProgram
import Definitions.hex_5a.hex_6f.Def_MIPRE_Foundations_Introspection_AuxiliaryDualDecode
import Definitions.hex_f7.hex_94.Def_MIPRE_Foundations_Introspection_AuxiliaryQuotientChecks
import Definitions.hex_ac.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingCoreProgram
import Definitions.hex_b6.hex_ca.Def_MIPRE_Foundations_Introspection_AuxiliarySourceQueries
import Definitions.hex_6e.hex_4b.Def_MIPRE_Foundations_Introspection_AuxiliaryScanStage
import Definitions.hex_b0.hex_b5.Def_MIPRE_Foundations_Introspection_AuxiliaryScanProgram
import Definitions.hex_8d.hex_99.Def_MIPRE_Foundations_Introspection_AuxiliaryScanCorrect
import Definitions.hex_1c.hex_32.Def_MIPRE_Foundations_Introspection_AuxiliaryRegisterProgram
import Definitions.hex_3a.hex_61.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingNextProgram
import Definitions.hex_07.hex_bc.Def_MIPRE_Foundations_Introspection_AuxiliaryHidingBoundaryProgram
import Definitions.hex_b4.hex_06.Def_MIPRE_Foundations_Introspection_SourcePaddingQueries
import Definitions.hex_38.hex_4c.Def_MIPRE_Foundations_Introspection_SourcePaddingQueryProg
import Definitions.hex_5b.hex_b9.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionProgram
import Definitions.hex_ba.hex_78.Def_MIPRE_Foundations_Introspection_SourcePaddingQueryCorrect
import Definitions.hex_71.hex_51.Def_MIPRE_Foundations_Introspection_PrefixGuard
import Definitions.hex_3c.hex_77.Def_MIPRE_Foundations_Introspection_AuxiliaryPrefixGuardProgram
import Definitions.hex_34.hex_ac.Def_MIPRE_Foundations_Introspection_GuardedAuxiliaryProgram
import Definitions.hex_99.hex_c8.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionCorrect
import Definitions.hex_39.hex_22.Def_MIPRE_Foundations_Introspection_TypedQuotientPredicate
import Definitions.hex_a3.hex_ea.Def_MIPRE_Foundations_Introspection_AuxiliaryAnswerCoding
import Definitions.hex_16.hex_fa.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionSoundness
import Definitions.hex_4c.hex_14.Def_MIPRE_Foundations_Introspection_AuxiliaryDecisionCompleteness
import Theorems.hex_cc.hex_8e.Thm_MIPRE_Introspection_AuxiliaryDecision_check_iff
import Theorems.hex_a5.hex_d9.Thm_MIPRE_Introspection_AuxiliaryDecision_directed_complete
import Theorems.hex_90.hex_a0.Thm_MIPRE_Introspection_AuxiliaryDecision_format_apply
import Theorems.hex_32.hex_f0.Thm_MIPRE_Introspection_AuxiliaryDecision_guarded_iff
import Theorems.hex_09.hex_f6.Thm_MIPRE_Introspection_AuxiliaryDecision_prefixGuard_canonical

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Introspection.AuxiliaryDecision
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryAnswer AuxiliaryProgram SourcePadding SourcePadding.Program
open Classical
set_option maxHeartbeats 100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]
variable {parameters : Parameters}
/-- The executable format check is the canonical auxiliary byte format. -/
theorem format_canonical (V : Verifier 7) (lam n Q R : ℕ)
    (t u : QuestionType P 7) (a b : BitStr) :
    format (canonical V lam n Q R parameters t u a b) = true ↔ Valid Q R t a := by
  rw [format_apply]
  rcases t with p | ⟨t,w⟩
  · change (true = true ↔ True)
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  · cases t <;> simp only [leftType, left, canonical, comp_apply, fst_apply, snd_apply,
      width, bounds, originalBound, leftBits, Valid]
    all_goals exact ⟨of_decide_eq_true, decide_eq_true⟩
end
end MIPRE.Introspection.AuxiliaryDecision

namespace MIPRE.Introspection.AuxiliaryDecision
noncomputable section
open Cost Cost.PolyTimeFun AuxiliaryAnswer AuxiliaryProgram SourcePadding SourcePadding.Program
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]
variable {parameters : Parameters}
theorem valid_bits {Q R : ℕ} (t : QuestionType P 7)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (hf : TypedPredicate.fits t a = true) (hb : answerBound R a) : Valid Q R t (bits a) := by
  rcases t with p | ⟨t,w⟩
  · cases a <;> simp_all [TypedPredicate.fits, Valid]
  · cases t <;> cases a <;> simp_all [TypedPredicate.fits, Valid, bits, answerBound,
      AnswerParser.pairValid, AnswerParser.tripleValid,
      AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _),
      AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _),
      CL.length_toBits]
end
end MIPRE.Introspection.AuxiliaryDecision

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryAnswer AuxiliaryProgram SourcePadding SourcePadding.Program
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]
variable {parameters : Parameters}
theorem _root_.solution (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (π : BitStr → Fin Q → CL.𝔽₂) (DP : P → P → BitStr → BitStr → Bool)
    (t u : QuestionType P 7) (a b : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (ha : answerBound ((2 ^ n)^lam) a) (hb : answerBound ((2 ^ n)^lam) b)
    (hga : PrefixGuard.holds (padded V hs) t a) (hgb : PrefixGuard.holds (padded V hs) u b)
    (hsa : sourceOutput (V.sampler.dim (2 ^ n)) t a)
    (hsb : sourceOutput (V.sampler.dim (2 ^ n)) u b)
    (hpa : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) =
        CL.toBits (π c))
    (hpb : ∀ p c, (p = X ∨ p = Z) → u = .inl p → b = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters u t (bits b) (bits a)) =
        CL.toBits (π c))
    (h : AuxiliaryQuotient.check (padded V hs) X Z π (sourcePredicate V hs) DP t u a b = true) :
    guarded U X Z project
      (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) = true := by
  simp only [AuxiliaryQuotient.check, Bool.and_eq_true] at h
  have hfa := h.1.1.1.1.1
  have hfb := h.1.1.1.1.2
  apply (guarded_iff U X Z project _).mpr
  refine ⟨(prefixGuard_canonical U V hV hn hs _ t u a (bits b) hfa).mpr hga,
    (prefixGuard_canonical U V hV hn hs _ u t b (bits a) hfb).mpr hgb, ?_⟩
  apply (check_iff U X Z project _).mpr
  refine ⟨(format_canonical V lam n Q _ t u _ _).mpr (valid_bits t a hfa ha),
    (format_canonical V lam n Q _ u t _ _).mpr (valid_bits u b hfb hb), ?_,
    directed_complete U X Z project V hV hn hs hQ hR π t u a b hfa hfb ha hb hga hgb
      hsa hsb hpa h.1.2,
    directed_complete U X Z project V hV hn hs hQ hR π u t b a hfb hfa hb ha hgb hga
      hsb hsa hpb h.2⟩
  intro htu
  change t = u at htu
  subst u
  have he := h.1.1.1.2
  simp only [↓reduceIte] at he
  by_cases hab : a = b
  · exact congrArg bits hab
  · simp only [hab, decide_false, Bool.false_eq_true] at he
end MIPRE.Introspection.AuxiliaryDecision
