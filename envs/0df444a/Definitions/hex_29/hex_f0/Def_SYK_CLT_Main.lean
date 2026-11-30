-- Prove2me | Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
-- name    : SYK_CLT_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:36:53.342034+00:00
-- url     : https://prove2.me/theorems/29f0de0f-dea1-5376-b3bb-768935ee49de
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Main.lean

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Definitions.hex_4b.hex_cf.Def_SYK_CLT_Limit_StandardizedCLT
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
namespace SYK.CLT
end SYK.CLT


