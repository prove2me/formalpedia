-- Prove2me | Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
-- name    : SYK_CLT_Chaos_PartitionDerivatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:32:17.188263+00:00
-- url     : https://prove2.me/theorems/d92bdd2c-828a-5755-a638-2b0881166539
-- title:
--   Partition Derivatives
-- statement:
--   Definitions and structural lemmas for Partition Derivatives, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
namespace SYK.CLT
@[expose] noncomputable def Setting.disorderMatrix {q : ℕ} (S : Setting q) (n : ℕ) :
    CouplingSpace (S.N n) q →L[ℝ] Matrix (S.d n) (S.d n) ℂ :=
  (normalizedHamiltonianLinear (S.params n) (S.majorana n)).toLinearMap.toContinuousLinearMap
end SYK.CLT


