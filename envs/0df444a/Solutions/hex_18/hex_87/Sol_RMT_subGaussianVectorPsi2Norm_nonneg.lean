-- Prove2me | solution 1 for RMT.subGaussianVectorPsi2Norm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:10.591434+00:00
-- url     : https://prove2.me/submissions/2fe1b076-058e-4d2a-99dd-ddba9bccb6a2

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    (hfin : HasFiniteSubGaussianVectorPsi2Norm X μ) :
    0 ≤ subGaussianVectorPsi2Norm X μ := by
  exact le_csInf hfin fun K hK => hK.1.le
end RMT
