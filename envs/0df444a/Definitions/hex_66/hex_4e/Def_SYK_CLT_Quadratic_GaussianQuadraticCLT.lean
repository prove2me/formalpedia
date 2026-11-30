-- Prove2me | Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
-- name    : SYK_CLT_Quadratic_GaussianQuadraticCLT
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:09:08.548442+00:00
-- url     : https://prove2.me/theorems/664e063a-a1cf-55be-a770-2ef783a12348
-- title:
--   Gaussian Quadratic CLT
-- statement:
--   Definitions and structural lemmas for Gaussian Quadratic CLT, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticCLT.lean

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
namespace SYK.CLT
variable {q : ℕ} (S : Setting q)
end SYK.CLT


