-- Prove2me | Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
-- name    : SYK_CLT_Limit_FiniteVariancePositivity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:03:00.050379+00:00
-- url     : https://prove2.me/theorems/d22f046e-ccc6-52c1-ab3f-eda5d691bd9a
-- title:
--   Finite Variance Positivity
-- statement:
--   Definitions and structural lemmas for Finite Variance Positivity, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/FiniteVariancePositivity.lean

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
open scoped Topology
namespace SYK.CLT
instance : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 (by norm_num)).isOpenPosMeasure
instance (N q : ℕ) : Measure.IsOpenPosMeasure
    (standardGaussianMeasure N q) := by
  unfold standardGaussianMeasure
    GaussianConcentration.standardGaussianMeasureOnEuclidean
  apply (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map
  exact WithLp.toLp_surjective 2
end SYK.CLT


