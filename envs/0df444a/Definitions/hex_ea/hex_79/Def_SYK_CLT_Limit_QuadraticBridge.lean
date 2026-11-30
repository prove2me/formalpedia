-- Prove2me | Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
-- name    : SYK_CLT_Limit_QuadraticBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:34:40.075247+00:00
-- url     : https://prove2.me/theorems/ea790b78-7d24-5e2f-9ff6-01699392f286
-- title:
--   Quadratic Bridge
-- statement:
--   Definitions and structural lemmas for Quadratic Bridge, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
namespace SYK.CLT
@[expose] noncomputable def quadraticGaussianLp (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    Lp ℝ 2 (gaussianCouplings ι) :=
  (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ •
    ∑ i : ι, hermiteLp (Pi.single i 2)
end SYK.CLT


