-- Prove2me | solution 1 for DeGiorgi.IsSupersolution.congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:48.82827+00:00
-- url     : https://prove2.me/submissions/6f0f518b-80bb-484a-bed9-8cff4e5962f8

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p


set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
namespace IsSupersolution
theorem _root_.solution
    {Ω : Set E} {A : EllipticCoeff d Ω} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hsuper : IsSupersolution A u) :
    IsSupersolution A v := by
  refine ⟨(MemW1pWitness.of_ae_eq huv (MemW1p.someWitness hsuper.1)).memW1p, ?_⟩
  intro hv φ hφ hφw hφ_nonneg
  let hu : MemW1pWitness 2 u Ω := MemW1pWitness.of_ae_eq huv.symm hv
  have hineq : 0 ≤ bilinFormOfCoeff A hu hφw := hsuper.2 hu φ hφ hφw hφ_nonneg
  exact hineq
end IsSupersolution
end DeGiorgi
