-- Prove2me | Definitions.hex_89.hex_a1.Def_MIPRE_Background_Introspection_BinaryExtraction
-- name    : MIPRE_Background_Introspection_BinaryExtraction
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T06:53:50.185338+00:00
-- url     : https://prove2.me/theorems/89a13a5c-2416-4201-bf0e-2fdc0cb4f2c5
-- title:
--   Definitions of BinaryExtraction: Transporting field-register extraction into binary coordinates This is an exact change of computational basis, using a…
-- statement:
--   The definitions of the module `MIPRE.Background.Introspection.BinaryExtraction` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Transporting field-register extraction into binary coordinates. This is an exact change of computational basis, using a self-dual field basis. It neither assumes nor proves the existence of QLD extraction witnesses.
--
--   **Definitions** (3): `MIPRE.Introspection.RestrictedSoundness.FieldExtraction` (The same three extraction estimates in the field computational basis, with ideal generalized Pauli projectors and genuine full-register…); `MIPRE.Introspection.RestrictedSoundness.FieldExtraction.mono` (Increasing the common error bound leaves the actual extraction data unchanged.); `MIPRE.Introspection.RestrictedSoundness.FieldExtraction.toBinary` (Exact field-to-binary conversion of the full extraction witness.).
--
--   **Embedded lemmas** (12): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `binaryX`, `binaryZ`, `binary_alice_error`, `binary_bob_error`, `binary_state_error`, `image_pull`, `pull_isometry`, `registerOp_aOp`, `registerOp_bOp`, `registerState_pull`, ….
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.Introspection.BinaryExtraction` (`MIPRE/Background/Introspection/BinaryExtraction.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 210 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/Introspection/BinaryExtraction.lean; blueprint cor:qld-binary, cor:qld-valid

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/Introspection/BinaryExtraction.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_d7.hex_f7.Def_MIPRE_Foundations_SAT_Succinct
import Definitions.hex_f2.hex_0c.Def_MIPRE_Foundations_SAT_Decoupled
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6e.hex_f4.Def_MIPRE_Foundations_SAT_Pcp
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
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_e8.hex_5c.Def_MIPRE_Foundations_POVMMix_B
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_4f.hex_e0.Def_MIPRE_Foundations_CL_Downsize
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_80.hex_ad.Def_MIPRE_Foundations_LowDegree_SelfDualize
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_f1.hex_61.Def_MIPRE_Foundations_Introspection_SeedSelectorProg
import Definitions.hex_c8.hex_aa.Def_MIPRE_Foundations_LowDegree_SelfDual
import Definitions.hex_09.hex_65.Def_MIPRE_Foundations_LowDegree_NormalBasis
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
import Definitions.hex_48.hex_9a.Def_MIPRE_Foundations_LowDegree_LineRestrict
import Definitions.hex_d3.hex_f5.Def_MIPRE_Background_LIDT_Adapter_Seeds
import Definitions.hex_eb.hex_56.Def_MIPRE_Background_LIDT_Adapter_Reparam
import Definitions.hex_e2.hex_e5.Def_MIPRE_Background_LIDT_Adapter_Strategy
import Definitions.hex_bd.hex_3a.Def_MIPRE_Foundations_StrategyDilation
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_56.hex_5a.Def_MIPRE_Background_QLD_Game
import Definitions.hex_18.hex_bc.Def_MIPRE_Background_QLD_CLPresentation
import Definitions.hex_00.hex_6c.Def_MIPRE_Background_QLD_CLBinary
import Definitions.hex_2d.hex_22.Def_MIPRE_Background_QLD_CLExplicitSeed
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_09.hex_f7.Def_MIPRE_Foundations_WeylBinary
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
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_ec.hex_9a.Def_MIPRE_Foundations_Introspection_SourcePadding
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
import Definitions.hex_8e.hex_92.Def_MIPRE_Foundations_Introspection_HonestMagicSquare
import Definitions.hex_f7.hex_4a.Def_MIPRE_Background_Introspection_HonestPauliObservables
import Definitions.hex_ac.hex_38.Def_MIPRE_Background_Introspection_HonestPauliMeasurements
import Definitions.hex_1b.hex_9e.Def_MIPRE_Foundations_Introspection_HonestCoreGame
import Definitions.hex_a2.hex_71.Def_MIPRE_Foundations_Introspection_HonestReading
import Definitions.hex_9a.hex_4e.Def_MIPRE_Foundations_Introspection_HonestParsed
import Definitions.hex_2f.hex_15.Def_MIPRE_Foundations_Introspection_HonestParsedHiding
import Definitions.hex_e9.hex_4d.Def_MIPRE_Foundations_Introspection_HonestCompleteAux
import Definitions.hex_69.hex_6b.Def_MIPRE_Foundations_Introspection_HonestPauliRegister
import Definitions.hex_32.hex_7e.Def_MIPRE_Foundations_Introspection_HonestSampling
import Definitions.hex_f7.hex_45.Def_MIPRE_Foundations_Introspection_HonestPauliEdges
import Definitions.hex_a4.hex_4a.Def_MIPRE_Background_LIDT_Adapter_Value
import Definitions.hex_46.hex_9a.Def_MIPRE_Background_Introspection_HonestPauliEdges
import Definitions.hex_72.hex_79.Def_MIPRE_Background_Introspection_HonestPauliGame
import Definitions.hex_3e.hex_ac.Def_MIPRE_Background_Introspection_BinaryMeasurements
import Definitions.hex_7c.hex_56.Def_MIPRE_Foundations_Introspection_PauliRestriction
import Definitions.hex_38.hex_89.Def_MIPRE_Background_QLD_CLTransport
import Definitions.hex_10.hex_17.Def_MIPRE_Background_Introspection_PauliRestriction
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_57.hex_42.Def_MIPRE_Foundations_Introspection_ValueStability
import Definitions.hex_54.hex_63.Def_MIPRE_Foundations_Introspection_IsometricStrategy
import Definitions.hex_1c.hex_4b.Def_MIPRE_Foundations_Introspection_PrefixLaw
import Definitions.hex_29.hex_cb.Def_MIPRE_Foundations_Introspection_PrefixConditioning
import Definitions.hex_30.hex_5a.Def_MIPRE_Foundations_Introspection_AmbientMixing
import Definitions.hex_f9.hex_9a.Def_MIPRE_Foundations_Introspection_AdaptivePrefixMixing
import Definitions.hex_1b.hex_f6.Def_MIPRE_Foundations_Introspection_AdaptiveInitialInvariant
import Definitions.hex_8c.hex_29.Def_MIPRE_Foundations_Introspection_AnswerRefinement
import Definitions.hex_89.hex_1c.Def_MIPRE_Foundations_Introspection_AdaptiveZFactor
import Definitions.hex_62.hex_a4.Def_MIPRE_Foundations_Introspection_PauliAuxEstimates
import Definitions.hex_52.hex_b1.Def_MIPRE_Foundations_Introspection_SamplingRegister
import Definitions.hex_ef.hex_86.Def_MIPRE_Foundations_Introspection_AdaptivePrefixAdvance
import Definitions.hex_37.hex_f4.Def_MIPRE_Foundations_Introspection_HidingInductionDilation
import Definitions.hex_f7.hex_ba.Def_MIPRE_Foundations_Introspection_StrategyReplacement
import Definitions.hex_8a.hex_30.Def_MIPRE_Foundations_Introspection_StrategyReplacementRegister
import Definitions.hex_35.hex_ce.Def_MIPRE_Foundations_Introspection_AdaptiveDilationTransport
import Definitions.hex_6c.hex_1f.Def_MIPRE_Foundations_Introspection_AdaptivePrefixReplacement
import Definitions.hex_66.hex_ab.Def_MIPRE_Foundations_Introspection_AdaptiveAnswerRefinement
import Definitions.hex_c3.hex_fa.Def_MIPRE_Foundations_Introspection_AdaptiveAnswerDecode
import Definitions.hex_37.hex_f7.Def_MIPRE_Foundations_Introspection_AdaptiveNextFactor
import Definitions.hex_81.hex_9a.Def_MIPRE_Foundations_Introspection_AdaptiveNextInvariant
import Definitions.hex_b0.hex_d3.Def_MIPRE_Foundations_Introspection_AdaptiveNextStrategy
import Definitions.hex_ca.hex_6d.Def_MIPRE_Foundations_Introspection_HidingInduction
import Definitions.hex_f7.hex_ae.Def_MIPRE_Foundations_Introspection_HidingBaseOperators
import Definitions.hex_05.hex_00.Def_MIPRE_Foundations_Introspection_ProductStageZTests
import Definitions.hex_46.hex_a9.Def_MIPRE_Foundations_Introspection_IntrospectCanonicalization
import Definitions.hex_64.hex_bf.Def_MIPRE_Foundations_Introspection_AdaptiveDecodedInvariant
import Definitions.hex_cd.hex_be.Def_MIPRE_Foundations_Introspection_AdaptiveInductionInvariant
import Definitions.hex_b9.hex_c1.Def_MIPRE_Foundations_Introspection_AdaptivePrefixMarginal
import Definitions.hex_23.hex_63.Def_MIPRE_Foundations_Introspection_AdaptiveAnswerMarginal
import Definitions.hex_5d.hex_e6.Def_MIPRE_Foundations_Introspection_ReadRigidity
import Definitions.hex_ec.hex_e4.Def_MIPRE_Foundations_Introspection_AdaptiveDualMarginal
import Definitions.hex_01.hex_21.Def_MIPRE_Foundations_Introspection_AdaptiveXSplit
import Definitions.hex_8e.hex_e9.Def_MIPRE_Foundations_Introspection_AdaptiveDualFactor
import Definitions.hex_4b.hex_80.Def_MIPRE_Foundations_Introspection_ProductStageReadTests
import Definitions.hex_68.hex_2d.Def_MIPRE_Foundations_Introspection_AdaptiveXTest
import Definitions.hex_e3.hex_54.Def_MIPRE_Foundations_Introspection_ErrorBounds
import Definitions.hex_a8.hex_f8.Def_MIPRE_Foundations_Introspection_AdaptiveStageBudget
import Definitions.hex_77.hex_f7.Def_MIPRE_Foundations_Introspection_RegisteredExtensionErrors
import Definitions.hex_0b.hex_36.Def_MIPRE_Foundations_Introspection_HidingNormalizerPrefix
import Definitions.hex_dd.hex_2c.Def_MIPRE_Foundations_Introspection_HidingRigidityOrientation
import Definitions.hex_e5.hex_e7.Def_MIPRE_Foundations_Introspection_HidingRigidityIteration
import Definitions.hex_a3.hex_ec.Def_MIPRE_Foundations_Introspection_HidingRigidityGame
import Definitions.hex_4f.hex_b3.Def_MIPRE_Foundations_Introspection_AdaptiveInductionStep
import Definitions.hex_7a.hex_88.Def_MIPRE_Foundations_Introspection_AdaptiveIterationBudget
import Definitions.hex_54.hex_f9.Def_MIPRE_Foundations_Introspection_AdaptiveInductionIteration
import Definitions.hex_8c.hex_e9.Def_MIPRE_Foundations_Introspection_AdaptivePlayerSwap
import Definitions.hex_5e.hex_32.Def_MIPRE_Foundations_Introspection_AdaptiveBobIteration
import Definitions.hex_39.hex_7b.Def_MIPRE_Foundations_Introspection_AdaptiveTwoSidedIteration
import Definitions.hex_bb.hex_60.Def_MIPRE_Foundations_Introspection_AdaptivePowerBudget
import Definitions.hex_69.hex_34.Def_MIPRE_Foundations_Introspection_AdaptiveTerminalInvariant
import Definitions.hex_59.hex_3f.Def_MIPRE_Foundations_Introspection_TerminalOptionExtraction
import Definitions.hex_c7.hex_84.Def_MIPRE_Foundations_Introspection_PrimitiveSoundness
import Definitions.hex_fb.hex_b9.Def_MIPRE_Foundations_Introspection_ExtractedStateSoundness
import Definitions.hex_32.hex_ed.Def_MIPRE_Foundations_Introspection_ValidPauliSoundness
import Definitions.hex_9f.hex_41.Def_MIPRE_Background_Introspection_RestrictedSoundness
import Definitions.hex_f2.hex_0e.Def_MIPRE_Background_QLD_CLExplicitTransport
import Definitions.hex_c1.hex_e5.Def_MIPRE_Foundations_GameTransportProjection
import Definitions.hex_d0.hex_16.Def_MIPRE_Background_Introspection_ExplicitGame
import Definitions.hex_bc.hex_c2.Def_MIPRE_Foundations_Introspection_SourcePaddingValue
import Definitions.hex_63.hex_e1.Def_MIPRE_Background_Introspection_RestrictedProfileSoundness
import Theorems.hex_58.hex_60.Thm_MIPRE_Introspection_norm_evec_comp_equiv
import Theorems.hex_6d.hex_7e.Thm_MIPRE_Introspection_registerEPR_equiv
import Theorems.hex_8b.hex_d7.Thm_MIPRE_Introspection_registerOp_kronecker
import Theorems.hex_02.hex_96.Thm_MIPRE_Introspection_registerOp_mulVec
import Theorems.hex_54.hex_16.Thm_MIPRE_Weyl_proj_wX_binEquiv
import Theorems.hex_0b.hex_ce.Thm_MIPRE_Weyl_proj_wZ
import Theorems.hex_ba.hex_24.Thm_MIPRE_Weyl_proj_wZ_binEquiv

/-! # Transporting field-register extraction into binary coordinates

This is an exact change of computational basis, using a self-dual field basis.
It neither assumes nor proves the existence of QLD extraction witnesses.
-/

noncomputable section
namespace MIPRE.Introspection.RestrictedSoundness
open Matrix Finset Classical BinaryComplete
open scoped Kronecker
set_option linter.unusedSectionVars false

section Reindex
variable {I J H K R S R' S' : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype R'] [DecidableEq R'] [Fintype S'] [DecidableEq S']

theorem pull_isometry (e : R' ≃ R) (V : Matrix R H ℂ) (hV : Vᴴ * V = 1) :
    (V.submatrix e id)ᴴ * V.submatrix e id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV]
  rfl

theorem image_pull (e : R' ≃ R) (V : Matrix R H ℂ) (M : Matrix H H ℂ) :
    isometricImage (V.submatrix e id) M = registerOp e (isometricImage V M) := by
  unfold isometricImage registerOp
  rw [Matrix.conjTranspose_submatrix]
  change V.submatrix e (Equiv.refl H) * M.submatrix (Equiv.refl H) (Equiv.refl H) *
    Vᴴ.submatrix (Equiv.refl H) e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem state_pull (e : R' ≃ R) (f : S' ≃ S)
    (V : Matrix R H ℂ) (W : Matrix S K ℂ) (ψ : H × K → ℂ) :
    isometricState (V.submatrix e id) (W.submatrix f id) ψ =
      isometricState V W ψ ∘ e.prodCongr f := rfl

theorem registerState_pull (e : J ≃ I) (ξ : H × K → ℂ) :
    registerState I ξ ∘ (e.prodCongr (Equiv.refl H)).prodCongr (e.prodCongr (Equiv.refl K)) =
      registerState J ξ := by
  funext p
  exact congrArg (fun z => z * ξ (p.1.2, p.2.2))
    (congrFun (registerEPR_equiv e) (p.1.1, p.2.1))

theorem snorm_pull (e : R' ≃ R) (ψ : R → ℂ) (M : Matrix R R ℂ) :
    snorm (ψ ∘ e) (registerOp e M) = snorm ψ M := by
  unfold snorm
  rw [registerOp_mulVec, norm_evec_comp_equiv]

theorem registerOp_aOp (e : R' ≃ R) (f : S' ≃ S) (M : Matrix R R ℂ) :
    registerOp (e.prodCongr f) (aOp M) = aOp (registerOp e M) := by
  simp only [aOp, registerOp_kronecker, registerOp_one]

theorem registerOp_bOp (e : R' ≃ R) (f : S' ≃ S) (M : Matrix S S ℂ) :
    registerOp (e.prodCongr f) (bOp M) = bOp (registerOp f M) := by
  simp only [bOp, registerOp_kronecker, registerOp_one]

end Reindex

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] {m t d : ℕ} [NeZero m]

/-- The same three extraction estimates in the field computational basis,
with ideal generalized Pauli projectors and genuine full-register answers. -/
structure FieldExtraction (hm : m ∣ Fintype.card F)
    (R : TensorProductStrategy (QLD.qldGame (d := d) hm)) (δ : ℝ) where
  dA : ℕ
  dB : ℕ
  ξ : Fin dA × Fin dB → ℂ
  ξ_unit : star ξ ⬝ᵥ ξ = 1
  VA : Matrix (QLD.Honest.Register F m × Fin dA) (Fin R.dA) ℂ
  VB : Matrix (QLD.Honest.Register F m × Fin dB) (Fin R.dB) ℂ
  VA_isometry : VAᴴ * VA = 1
  VB_isometry : VBᴴ * VB = 1
  state_error : ‖evec (isometricState VA VB R.ψ -
    registerState (QLD.Honest.Register F m) ξ)‖ ≤ δ
  X_error : ∑ x : QLD.Honest.Register F m,
    snorm (registerState (QLD.Honest.Register F m) ξ) (aOp
      (isometricImage VA (R.PA.M (.pauli .X) (.pauliAns x)) -
        (aOp (Weyl.proj Weyl.wX x) : Matrix (QLD.Honest.Register F m × Fin dA) _ ℂ))) ^ 2 ≤ δ
  Z_error : ∑ z : QLD.Honest.Register F m,
    snorm (registerState (QLD.Honest.Register F m) ξ) (bOp
      (isometricImage VB (R.PB.M (.pauli .Z) (.pauliAns z)) -
        (aOp (Weyl.proj Weyl.wZ z) : Matrix (QLD.Honest.Register F m × Fin dB) _ ℂ))) ^ 2 ≤ δ

/-- Increasing the common error bound leaves the actual extraction data unchanged. -/
def FieldExtraction.mono {hm : m ∣ Fintype.card F}
    {R : TensorProductStrategy (QLD.qldGame (d := d) hm)} {δ δ' : ℝ}
    (w : FieldExtraction hm R δ) (h : δ ≤ δ') : FieldExtraction hm R δ' where
  dA := w.dA
  dB := w.dB
  ξ := w.ξ
  ξ_unit := w.ξ_unit
  VA := w.VA
  VB := w.VB
  VA_isometry := w.VA_isometry
  VB_isometry := w.VB_isometry
  state_error := w.state_error.trans h
  X_error := w.X_error.trans h
  Z_error := w.Z_error.trans h

theorem binaryX (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) (x : Seed m t) :
    registerOp (Weyl.binEquiv b).symm
      (Weyl.proj Weyl.wX ((Weyl.binEquiv b).symm x)) = Honest.pauliXReadout (some x) := by
  have h := Weyl.proj_wX_binEquiv hb ((Weyl.binEquiv (n := Fin m → Bool) b).symm x)
  simp only [Equiv.apply_symm_apply] at h
  rw [← h, Honest.pauliXReadout_some]
  exact registerOp_inv (Weyl.binEquiv b) _

theorem binaryZ (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) (x : Seed m t) :
    registerOp (Weyl.binEquiv b).symm
      (Weyl.proj Weyl.wZ ((Weyl.binEquiv b).symm x)) =
      readout (some : Seed m t → Option (Seed m t)) (some x) := by
  have h := Weyl.proj_wZ_binEquiv hb ((Weyl.binEquiv (n := Fin m → Bool) b).symm x)
  simp only [Equiv.apply_symm_apply] at h
  rw [← h]
  change registerOp (Weyl.binEquiv b).symm (registerOp (Weyl.binEquiv b) _) = _
  rw [registerOp_inv]
  ext i j
  by_cases hij : i = j <;> simp [hij, Weyl.proj_wZ, Weyl.zProj_apply, readout]

section ErrorTransport
variable {H K H₀ K₀ : Type*}
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype H₀] [DecidableEq H₀] [Fintype K₀] [DecidableEq K₀]
  (b : Module.Basis (Fin t) (ZMod 2) F) (hb : LowDegree.IsSelfDualBasis b)
  (ξ : H × K → ℂ)

theorem binary_state_error
    (V : Matrix (QLD.Honest.Register F m × H) H₀ ℂ)
    (W : Matrix (QLD.Honest.Register F m × K) K₀ ℂ) (ψ : H₀ × K₀ → ℂ) :
    ‖evec (isometricState
      (V.submatrix ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl H)) id)
      (W.submatrix ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl K)) id) ψ -
        registerState (Seed m t) ξ)‖ =
      ‖evec (isometricState V W ψ - registerState (QLD.Honest.Register F m) ξ)‖ := by
  rw [state_pull, ← registerState_pull (Weyl.binEquiv b).symm ξ]
  exact norm_evec_comp_equiv
    (((Weyl.binEquiv b).symm.prodCongr (Equiv.refl H)).prodCongr
      ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl K)))
    (isometricState V W ψ - registerState (QLD.Honest.Register F m) ξ)

include hb in
theorem binary_alice_error
    (V : Matrix (QLD.Honest.Register F m × H) H₀ ℂ) (M : Matrix H₀ H₀ ℂ) (x : Seed m t) :
    snorm (registerState (Seed m t) ξ) (aOp
      (isometricImage (V.submatrix ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl H)) id) M -
        (aOp (Honest.pauliXReadout (some x)) : Matrix (Seed m t × H) _ ℂ))) =
    snorm (registerState (QLD.Honest.Register F m) ξ) (aOp
      (isometricImage V M -
        (aOp (Weyl.proj Weyl.wX ((Weyl.binEquiv b).symm x)) :
          Matrix (QLD.Honest.Register F m × H) _ ℂ))) := by
  rw [image_pull, ← binaryX b hb x,
    ← registerOp_aOp (Weyl.binEquiv b).symm (Equiv.refl H), ← registerOp_sub,
    ← registerState_pull (Weyl.binEquiv b).symm ξ,
    ← registerOp_aOp _ ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl K)), snorm_pull]

include hb in
theorem binary_bob_error
    (V : Matrix (QLD.Honest.Register F m × K) K₀ ℂ) (M : Matrix K₀ K₀ ℂ) (x : Seed m t) :
    snorm (registerState (Seed m t) ξ) (bOp
      (isometricImage (V.submatrix ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl K)) id) M -
        (aOp (readout (some : Seed m t → Option (Seed m t)) (some x)) :
          Matrix (Seed m t × K) _ ℂ))) =
    snorm (registerState (QLD.Honest.Register F m) ξ) (bOp
      (isometricImage V M -
        (aOp (Weyl.proj Weyl.wZ ((Weyl.binEquiv b).symm x)) :
          Matrix (QLD.Honest.Register F m × K) _ ℂ))) := by
  rw [image_pull, ← binaryZ b hb x,
    ← registerOp_aOp (Weyl.binEquiv b).symm (Equiv.refl K), ← registerOp_sub,
    ← registerState_pull (Weyl.binEquiv b).symm ξ,
    ← registerOp_bOp ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl H)) _, snorm_pull]

end ErrorTransport

/-- Exact field-to-binary conversion of the full extraction witness. State
distance and both valid-answer error sums keep precisely the same bound. -/
def FieldExtraction.toBinary {hm : m ∣ Fintype.card F}
    {R : TensorProductStrategy (QLD.qldGame (d := d) hm)} {δ : ℝ}
    (w : FieldExtraction hm R δ) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hb : LowDegree.IsSelfDualBasis b) : Extraction hm b R δ where
  dA := w.dA
  dB := w.dB
  ξ := w.ξ
  ξ_unit := w.ξ_unit
  VA := w.VA.submatrix ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl (Fin w.dA))) id
  VB := w.VB.submatrix ((Weyl.binEquiv b).symm.prodCongr (Equiv.refl (Fin w.dB))) id
  VA_isometry := pull_isometry _ _ w.VA_isometry
  VB_isometry := pull_isometry _ _ w.VB_isometry
  state_error := by rw [binary_state_error b w.ξ]; exact w.state_error
  X_error := by
    simp only [binary_alice_error b hb w.ξ, validAnswer]
    have he := Equiv.sum_comp (Weyl.binEquiv (n := Fin m → Bool) b).symm
      (fun x => snorm (registerState (QLD.Honest.Register F m) w.ξ) (aOp
        (isometricImage w.VA (R.PA.M (.pauli .X) (.pauliAns x)) -
          (aOp (Weyl.proj Weyl.wX x) : Matrix (QLD.Honest.Register F m × Fin w.dA) _ ℂ))) ^ 2)
    exact he.le.trans w.X_error
  Z_error := by
    simp only [binary_bob_error b hb w.ξ, validAnswer]
    have he := Equiv.sum_comp (Weyl.binEquiv (n := Fin m → Bool) b).symm
      (fun x => snorm (registerState (QLD.Honest.Register F m) w.ξ) (bOp
        (isometricImage w.VB (R.PB.M (.pauli .Z) (.pauliAns x)) -
          (aOp (Weyl.proj Weyl.wZ x) : Matrix (QLD.Honest.Register F m × Fin w.dB) _ ℂ))) ^ 2)
    exact he.le.trans w.Z_error

section SourceSoundness
variable {A I : Type} [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype I] [DecidableEq I] {ℓ : ℕ}

end SourceSoundness

end MIPRE.Introspection.RestrictedSoundness
end


