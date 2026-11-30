-- Prove2me | Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
-- name    : SYK_CLT_Chaos_HigherChaosProjection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:32:52.968962+00:00
-- url     : https://prove2.me/theorems/24ac9fa3-c07d-57ae-848f-0ebeebb1513a
-- title:
--   Higher Chaos Projection
-- statement:
--   Definitions and structural lemmas for Higher Chaos Projection, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
end SYK.CLT


