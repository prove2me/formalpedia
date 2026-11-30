-- Prove2me | Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
-- name    : SYK_CLT_Chaos_PartitionHigherDerivatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:32:37.531597+00:00
-- url     : https://prove2.me/theorems/e11d5ed8-52b8-5c45-b45b-64e9db69236e
-- title:
--   Partition Higher Derivatives
-- statement:
--   Definitions and structural lemmas for Partition Higher Derivatives, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
end SYK.CLT


