-- Prove2me | Definitions.hex_07.hex_c2.Def_NewtonianLipschitz
-- name    : NewtonianLipschitz
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T03:54:11.00897+00:00
-- url     : https://prove2.me/theorems/07c24503-cb40-4e48-ae0f-e82932fc6d89
-- title:
--   Newtonian Lipschitz
-- statement:
--   Definitions and structural lemmas for Newtonian Lipschitz, from alexodas and contributors's pinned Sharp Newtonian field Lipschitz bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/alexodas/NewtonianLipschitzOptimality/blob/74f12a8510a4b0087b56f2b309e6ad99fbd26420/NewtonianLipschitz.lean

module
public import Definitions.hex_77.hex_39.Def_NewtonianLipschitz_Derivative
public import Definitions.hex_6f.hex_70.Def_NewtonianLipschitz_Clearance
public import Definitions.hex_12.hex_8a.Def_NewtonianLipschitz_FiniteSources
public import Definitions.hex_1a.hex_f9.Def_NewtonianLipschitz_CubicCandidate
public import Definitions.hex_37.hex_ab.Def_NewtonianLipschitz_ScalarMaximum
public import Definitions.hex_f0.hex_b3.Def_NewtonianLipschitz_NormalizedSharpBound
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
public import Definitions.hex_1d.hex_c8.Def_NewtonianLipschitz_JacobianNormalization
public import Definitions.hex_74.hex_b9.Def_NewtonianLipschitz_JacobianAxisBounds
public import Definitions.hex_da.hex_e9.Def_NewtonianLipschitz_JacobianSignedBounds
public import Definitions.hex_4d.hex_8a.Def_NewtonianLipschitz_JacobianCartesianBound
public import Definitions.hex_9e.hex_ff.Def_NewtonianLipschitz_JacobianOperatorAction
public import Definitions.hex_b7.hex_f6.Def_NewtonianLipschitz_JacobianOperatorNorm
public import Definitions.hex_87.hex_42.Def_NewtonianLipschitz_JacobianSharpWitness
public import Definitions.hex_27.hex_80.Def_NewtonianLipschitz_JacobianOperatorWitness
public import Definitions.hex_76.hex_66.Def_NewtonianLipschitz_ConvexSharp
public import Definitions.hex_84.hex_8b.Def_NewtonianLipschitz_CartesianBoxSharp
public import Definitions.hex_ee.hex_df.Def_NewtonianLipschitz_DerivativeCoefficientMinimality
public import Definitions.hex_5f.hex_2f.Def_NewtonianLipschitz_DerivativeAttainingDirection
public import Definitions.hex_c0.hex_76.Def_NewtonianLipschitz_AdmissibleCriticalDirection
public import Definitions.hex_2d.hex_57.Def_NewtonianLipschitz_AdmissibleSecantPairs
public import Definitions.hex_76.hex_42.Def_NewtonianLipschitz_LongSeparation
public import Definitions.hex_34.hex_b8.Def_NewtonianLipschitz_CommonSafeFace
public import Definitions.hex_cc.hex_7b.Def_NewtonianLipschitz_CrossFaceTwoHop
public import Definitions.hex_89.hex_a4.Def_NewtonianLipschitz_TangentialAlgebra
public import Definitions.hex_82.hex_54.Def_NewtonianLipschitz_ConditionalFiniteSource
public import Definitions.hex_c8.hex_f6.Def_NewtonianLipschitz_SafePlaneReduction
public import Definitions.hex_9f.hex_8d.Def_NewtonianLipschitz_PhysicalTangentialNormalized
public import Definitions.hex_29.hex_45.Def_NewtonianLipschitz_PhysicalTangentialFirstAxis
public import Definitions.hex_06.hex_29.Def_NewtonianLipschitz_PhysicalTangentialAllAxes
public import Definitions.hex_7c.hex_f4.Def_NewtonianLipschitz_SafePlaneFiniteDifference
public import Definitions.hex_c7.hex_a8.Def_NewtonianLipschitz_UnconditionalFiniteSource
public import Definitions.hex_32.hex_de.Def_NewtonianLipschitz_ConvexBaseline
public import Definitions.hex_36.hex_57.Def_NewtonianLipschitz_ConvexImproved
public import Definitions.hex_bc.hex_a1.Def_NewtonianLipschitz_JacobianRows
public import Definitions.hex_e7.hex_e8.Def_NewtonianLipschitz_JacobianMatrix
set_option autoImplicit true
@[expose] public section


