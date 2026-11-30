-- Prove2me | Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
-- name    : SYK_CLT_Limit_QuadraticGaussianVariance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:35:35.58068+00:00
-- url     : https://prove2.me/theorems/9fb97296-ac6d-5dd2-856c-655b1b948947
-- title:
--   Quadratic Gaussian Variance
-- statement:
--   Definitions and structural lemmas for Quadratic Gaussian Variance, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean

module
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
end SYK.CLT


