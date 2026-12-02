-- Prove2me | solution 1 for DeGiorgi.MemW01p.memW1p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:39:40.96416+00:00
-- url     : https://prove2.me/submissions/0309ef1f-9c42-4588-8191-81c05319f0c3

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
namespace MemW01p
theorem _root_.solution
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : MemW01p p f Ω μ) :
    MemW1p p f Ω μ :=
  hf.1
end MemW01p
end DeGiorgi
