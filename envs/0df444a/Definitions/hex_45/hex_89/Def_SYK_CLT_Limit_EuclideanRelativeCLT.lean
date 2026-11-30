-- Prove2me | Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
-- name    : SYK_CLT_Limit_EuclideanRelativeCLT
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:35:20.955186+00:00
-- url     : https://prove2.me/theorems/45891e68-b316-5dd4-bb5b-273845aff6a7
-- title:
--   Euclidean Relative CLT
-- statement:
--   Definitions and structural lemmas for Euclidean Relative CLT, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
namespace SYK.CLT
end SYK.CLT


