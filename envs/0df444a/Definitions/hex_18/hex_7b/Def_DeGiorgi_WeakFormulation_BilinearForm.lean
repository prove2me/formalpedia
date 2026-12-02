-- Prove2me | Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
-- name    : DeGiorgi_WeakFormulation_BilinearForm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:49:01.267149+00:00
-- url     : https://prove2.me/theorems/187bcf74-417d-5a46-8ef4-e697c3a34976
-- title:
--   Bilinear Form
-- statement:
--   Definitions and structural lemmas for Bilinear Form, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
def bilinFormIntegrandOfCoeff {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) : E → ℝ :=
  fun x => ⟪matMulE (A.a x) (hu.weakGrad x), hv.weakGrad x⟫_ℝ
noncomputable def bilinFormOfCoeff {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) : ℝ :=
  ∫ x in Ω, bilinFormIntegrandOfCoeff A hu hv x
def divergenceRHSIntegrandOfField {Ω : Set E} {v : E → ℝ}
    (F : E → E) (hv : MemW1pWitness 2 v Ω) : E → ℝ :=
  fun x => ⟪F x, hv.weakGrad x⟫_ℝ
noncomputable def divergenceRHSOfField {Ω : Set E} {v : E → ℝ}
    (F : E → E) (hv : MemW1pWitness 2 v Ω) : ℝ :=
  -∫ x in Ω, divergenceRHSIntegrandOfField F hv x
noncomputable def weakProblemRHSOfField {Ω : Set E}
    (F : E → E) : (E → ℝ) → ℝ := by
  classical
  intro v
  exact
    if hv0 : MemH01 v Ω then
      divergenceRHSOfField F (DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0))
    else
      0
noncomputable def weakProblemRHSOfFieldAndDatum {Ω : Set E}
    (A : EllipticCoeff d Ω) (F : E → E)
    {u₀ : E → ℝ} (hu₀ : MemW1pWitness 2 u₀ Ω) :
    (E → ℝ) → ℝ := by
  classical
  intro v
  exact
    if hv0 : MemH01 v Ω then
      let hv0w : MemW1pWitness 2 v Ω :=
        DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0)
      divergenceRHSOfField F hv0w - bilinFormOfCoeff A hu₀ hv0w
    else
      0
end DeGiorgi


