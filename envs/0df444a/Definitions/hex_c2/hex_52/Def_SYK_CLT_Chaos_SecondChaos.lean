-- Prove2me | Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
-- name    : SYK_CLT_Chaos_SecondChaos
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:32:34.970152+00:00
-- url     : https://prove2.me/theorems/c2520be5-2035-5b90-9743-1827ab52f575
-- title:
--   Second Chaos
-- statement:
--   Definitions and structural lemmas for Second Chaos, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaos.lean

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
noncomputable def diagonalMultiIndices (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset (ι → ℕ) :=
  (multiIndicesOfDegree (ι := ι) 2).filter (fun α => ∃ I, α = Pi.single I 2)
end SYK.CLT


