-- Prove2me | Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
-- name    : SYK_CLT_Chaos_HigherChaosRemainder
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:33:09.75813+00:00
-- url     : https://prove2.me/theorems/9af09867-74ae-5ed5-ab4e-f0cb3e85d912
-- title:
--   Higher Chaos Remainder
-- statement:
--   Definitions and structural lemmas for Higher Chaos Remainder, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
@[expose] noncomputable def Setting.higherChaosRemainderLp {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q)) :=
  S.YGaussianLp β n -
    ∑ r ∈ Finset.range 3, hermiteDegreeProjection r (S.YGaussianLp β n)
end SYK.CLT


