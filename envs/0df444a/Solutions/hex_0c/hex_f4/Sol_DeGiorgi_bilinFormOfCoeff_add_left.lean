-- Prove2me | solution 1 for DeGiorgi.bilinFormOfCoeff_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:52:25.888774+00:00
-- url     : https://prove2.me/submissions/b8fa207c-2fda-4189-b4a2-6e2e8a765e09

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
import Theorems.hex_63.hex_a0.Thm_DeGiorgi_bilinFormIntegrandOfCoeff_add_left
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u₁ u₂ v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu₁ : MemW1pWitness 2 u₁ Ω)
    (hu₂ : MemW1pWitness 2 u₂ Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormOfCoeff A (hu₁.add hu₂) hv =
      bilinFormOfCoeff A hu₁ hv + bilinFormOfCoeff A hu₂ hv := by
  rw [bilinFormOfCoeff, bilinFormOfCoeff, bilinFormOfCoeff,
    bilinFormIntegrandOfCoeff_add_left]
  exact
    integral_add
      (integrable_bilinFormIntegrandOfCoeff A hu₁ hv)
      (integrable_bilinFormIntegrandOfCoeff A hu₂ hv)
end DeGiorgi
