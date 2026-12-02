-- Prove2me | solution 1 for DeGiorgi.holder_Moser_of_homogeneousWeakSolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:13:59.936331+00:00
-- url     : https://prove2.me/submissions/0afd23a4-294c-4ac7-8c2f-d3e4e1f8e4d2

import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Definitions.hex_95.hex_58.Def_DeGiorgi_Holder_PublicEstimate
import Theorems.hex_a6.hex_dc.Thm_DeGiorgi_holder_Moser
import Theorems.hex_58.hex_61.Thm_DeGiorgi_isHomogeneousWeakSolution_isSolution


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hweak : IsHomogeneousWeakSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume) :
    ∃ v : E → ℝ,
      (∀ᵐ x ∂μ1, v x = u x) ∧
      ∃ α > 0,
        Real.exp (-(C_holder_Moser d * A.1.Λ ^ ((1 : ℝ) / 2))) ≤ α ∧
        ∀ x ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
        ∀ y ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
          |v x - v y| ≤
            C_holder_Moser d * A.1.Λ ^ ((d : ℝ) / (2 * p₀)) *
              (p₀ / (p₀ - 1)) ^ ((d : ℝ) / p₀) *
              (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) ^ ((1 : ℝ) / p₀) *
              ‖x - y‖ ^ α := by
  exact holder_Moser hd A hp₀ (isHomogeneousWeakSolution_isSolution hweak) hInt
end DeGiorgi
