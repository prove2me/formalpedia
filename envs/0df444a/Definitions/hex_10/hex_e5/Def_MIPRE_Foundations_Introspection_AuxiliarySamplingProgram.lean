-- Prove2me | Definitions.hex_10.hex_e5.Def_MIPRE_Foundations_Introspection_AuxiliarySamplingProgram
-- name    : MIPRE_Foundations_Introspection_AuxiliarySamplingProgram
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T03:08:47.1642+00:00
-- url     : https://prove2.me/theorems/10e52ab4-3755-4d75-8e51-402c78e751ee
-- title:
--   Definitions of AuxiliarySamplingProgram: A total clocked full-register sampling check The program reads `(level, role, n, Q, R, s, left, right)` with binary…
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.AuxiliarySamplingProgram` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). A total clocked full-register sampling check. The program reads `(level, role, n, Q, R, s, left, right)` with binary parameters. Both answers contain Q-bit registers; only the Introspect register must vanish past s. The Sample seed is freely supported on the full register. The actual source marginal query receives its first s bits at index 2^n. A timeout or malformed source result rejects.
--
--   **Definitions** (17): `MIPRE.Introspection.AuxiliaryProgram.SamplingInput`; `MIPRE.Introspection.AuxiliaryProgram.SamplingRawReady`; `MIPRE.Introspection.AuxiliaryProgram.SamplingReady`; `MIPRE.Introspection.AuxiliaryProgram.instDecidableSamplingRawReady`; `MIPRE.Introspection.AuxiliaryProgram.instDecidableSamplingReady`; `MIPRE.Introspection.AuxiliaryProgram.readRole`; `MIPRE.Introspection.AuxiliaryProgram.readSamplingInput`; `MIPRE.Introspection.AuxiliaryProgram.samplingCall` (The marginal query contains the original seed length, not the padded length.); `MIPRE.Introspection.AuxiliaryProgram.samplingExpected`; `MIPRE.Introspection.AuxiliaryProgram.samplingFields`; `MIPRE.Introspection.AuxiliaryProgram.samplingLevel`; `MIPRE.Introspection.AuxiliaryProgram.samplingPost`; `MIPRE.Introspection.AuxiliaryProgram.samplingProg`; `MIPRE.Introspection.AuxiliaryProgram.samplingReady`; `MIPRE.Introspection.AuxiliaryProgram.samplingResult`; `MIPRE.Introspection.AuxiliaryProgram.samplingRole`; `MIPRE.Introspection.AuxiliaryProgram.samplingRoute`.
--
--   **Embedded lemmas** (2): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `readRole_encode`, `readSamplingInput_encode`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.AuxiliarySamplingProgram` (`MIPRE/Foundations/Introspection/AuxiliarySamplingProgram.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 122 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/AuxiliarySamplingProgram.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/AuxiliarySamplingProgram.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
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
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode
import Theorems.hex_49.hex_db.Thm_MIPRE_Cost_Eval_deterministic
import Theorems.hex_47.hex_e5.Thm_MIPRE_Cost_Prog_routeOneCall_direct
import Theorems.hex_35.hex_d8.Thm_MIPRE_Cost_Prog_routeOneCall_indirect
import Theorems.hex_d7.hex_a8.Thm_MIPRE_Cost_encode_injective

/-! # A total clocked full-register sampling check

The program reads `(level, role, n, Q, R, s, left, right)` with binary
parameters. Both answers contain Q-bit registers; only the Introspect
register must vanish past s. The Sample seed is freely supported on the
full register. The actual source marginal query receives its first s bits
at index 2^n. A timeout or malformed source result rejects.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryProgram
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program
open SourceCompiler (GuardInput inputIndex inputQ inputR inputDim inputLeft inputRight leftParts rightParts readInput)

abbrev SamplingInput := ℕ × Bool × GuardInput

def samplingLevel : PolyTimeFun SamplingInput ℕ := fst
def samplingRole : PolyTimeFun SamplingInput Bool := fst.comp snd
def samplingFields : PolyTimeFun SamplingInput GuardInput := snd.comp snd

def readRole : PolyTimeFun Data Bool := equal (PolyTimeFun.id Data) (const (encode true))

@[simp] theorem readRole_encode (w : Bool) : readRole (encode w) = w := by
  cases w <;> simp [readRole,equal]

def readSamplingInput : PolyTimeFun Data SamplingInput :=
  (readNat.comp treeHead).pair (((readRole.comp treeHead).comp treeTail).pair
    (readInput.comp (treeTail.comp treeTail)))

@[simp] theorem readSamplingInput_encode (x : SamplingInput) :
    readSamplingInput (encode x) = x := by
  rcases x with ⟨j,w,x⟩
  simp [readSamplingInput,encode_prod,readNat_encode]
  exact readRole_encode w

def SamplingReady (x : SamplingInput) : Prop :=
  1 ≤ x.1 ∧ inputDim x.2.2 ≤ inputQ x.2.2 ∧
  outerCheck x.2.2 = true ∧ pairLeft x.2.2 = true ∧ pairRight x.2.2 = true ∧
  SourceCompiler.InSource (inputDim x.2.2) (leftParts x.2.2).1 ∧
  (leftParts x.2.2).2 = (rightParts x.2.2).2

instance (x : SamplingInput) : Decidable (SamplingReady x) := inferInstanceAs (Decidable (_ ∧ _))

def samplingReady : PolyTimeFun SamplingInput Bool :=
  andCheck (ap₂ leNat (const 1) samplingLevel) <|
  (andCheck (ap₂ leNat inputDim inputQ) <|
    andCheck outerCheck <| andCheck pairLeft <| andCheck pairRight <|
      andCheck (SourceCompiler.sourceCheck.comp ((fst.comp leftParts).pair inputDim))
        (equal (snd.comp leftParts) (snd.comp rightParts))).comp samplingFields

def SamplingRawReady (x : Data) : Prop :=
  x = encode (readSamplingInput x) ∧ SamplingReady (readSamplingInput x)

instance (x : Data) : Decidable (SamplingRawReady x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The marginal query contains the original seed length, not the padded length. -/
def samplingCall : PolyTimeFun SamplingInput Data :=
  let fields := samplingFields
  let z := DynamicParser.takeBits.comp (((fst.comp rightParts).comp fields).pair (inputDim.comp fields))
  encoded.comp ((inputIndex.comp fields).pair
    ((const (1 : ℕ)).pair (samplingRole.pair (samplingLevel.pair (z.pair (const ([] : BitStr)))))))

def samplingRoute : PolyTimeFun Data (Bool × Data) :=
  let call := (const true).pair (ap₂ treePair (samplingCall.comp readSamplingInput) (PolyTimeFun.id Data))
  ite (andCheck (equal (PolyTimeFun.id Data) (encoded.comp readSamplingInput))
      (samplingReady.comp readSamplingInput)) call (const (false,encode false))

def samplingExpected : PolyTimeFun SamplingInput Data :=
  ap₂ treePair (const (encode true)) (encoded.comp (DynamicParser.takeBits.comp
    (((fst.comp leftParts).comp samplingFields).pair (inputDim.comp samplingFields))))

def samplingPost : PolyTimeFun (Data × Data) Data :=
  encoded.comp (equal snd (samplingExpected.comp (readSamplingInput.comp fst)))

def samplingProg (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) : Prog :=
  routeOneCall samplingRoute (ClockSimulation.prog k lam U S) samplingPost

def samplingResult (k lam : ℕ) (S : Prog) (x : SamplingInput) : Data :=
  clockedResult S (ClockSimulation.reindexed (samplingCall x))
    (ansBound k lam (ClockSimulation.indexReader (samplingCall x)))

end MIPRE.Introspection.AuxiliaryProgram
end


