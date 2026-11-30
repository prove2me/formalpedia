-- Prove2me | Definitions.hex_81.hex_1c.Def_LeanPool_CencovPetz
-- name    : LeanPool_CencovPetz
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T17:29:33.61832+00:00
-- url     : https://prove2.me/theorems/811cd669-f560-4875-ba19-2e2a70be2c45
-- title:
--   Cencov Petz
-- statement:
--   Definitions and structural lemmas for Cencov Petz, from Adam Benenson; LeanPool contributors's pinned Finite Čencov–Petz uniqueness development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CencovPetz.lean

module
public import Definitions.hex_b9.hex_97.Def_LeanPool_CencovPetz_Basic
public import Definitions.hex_9e.hex_9a.Def_LeanPool_CencovPetz_CencovFinite
public import Definitions.hex_0c.hex_1b.Def_LeanPool_CencovPetz_CencovSplitPoint
public import Definitions.hex_3c.hex_13.Def_LeanPool_CencovPetz_ContinuousExtension
public import Definitions.hex_00.hex_d2.Def_LeanPool_CencovPetz_FisherContinuity
public import Definitions.hex_58.hex_a3.Def_LeanPool_CencovPetz_LeftInverseIsometry
public import Definitions.hex_e6.hex_08.Def_LeanPool_CencovPetz_MarkovMorphism
public import Definitions.hex_fe.hex_86.Def_LeanPool_CencovPetz_MonotoneMetric
public import Definitions.hex_7a.hex_bd.Def_LeanPool_CencovPetz_PermutationInvariance
public import Definitions.hex_83.hex_ab.Def_LeanPool_CencovPetz_PermutationInvariantBilinForm
public import Definitions.hex_74.hex_25.Def_LeanPool_CencovPetz_RationalDensity
public import Definitions.hex_87.hex_37.Def_LeanPool_CencovPetz_RationalPoint
public import Definitions.hex_b7.hex_13.Def_LeanPool_CencovPetz_Replication
public import Definitions.hex_1f.hex_4a.Def_LeanPool_CencovPetz_ReplicationInvariance
public import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
public import Definitions.hex_ca.hex_0c.Def_LeanPool_CencovPetz_SimplexTopology
public import Definitions.hex_bb.hex_ac.Def_LeanPool_CencovPetz_Splitting
public import Definitions.hex_d9.hex_76.Def_LeanPool_CencovPetz_SplittingInvariance
public import Definitions.hex_3a.hex_76.Def_LeanPool_CencovPetz_SplittingUniform
public import Definitions.hex_ff.hex_93.Def_LeanPool_CencovPetz_SufficientStatistic
public import Definitions.hex_16.hex_4e.Def_LeanPool_CencovPetz_Uniform
public import Definitions.hex_07.hex_1e.Def_LeanPool_CencovPetz_UniformScalarConstant
public import Definitions.hex_75.hex_b4.Def_LeanPool_CencovPetz_UniformScalarMultiple
public import Definitions.hex_50.hex_b7.Def_LeanPool_CencovPetz_UniformSimplex
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.ContinuousFunctionalCalculus
set_option autoImplicit true
@[expose] public section
@[expose] public section


