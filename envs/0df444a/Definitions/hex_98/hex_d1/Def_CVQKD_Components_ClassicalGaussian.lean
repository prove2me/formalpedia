-- Prove2me | Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
-- name    : CVQKD_Components_ClassicalGaussian
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:45.509137+00:00
-- url     : https://prove2.me/theorems/98d1b1b9-9279-5e18-ac4b-dbba39da3751
-- title:
--   CVQKD definitions for Components / ClassicalGaussian
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClassicalGaussian` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Normalization and literal coordinate products for the proposed classical density. The actual occupation-space density identity is proved separately. Specifically, it provides `classicalDensity_eq_prod`, `gaussianDensity_eq_prod`, `gaussianDensity_strictPositive`, `integrable_classicalDensity_fiber`, `integral_classicalDensity_fiber`, `scalarGaussianDensity` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClassicalGaussian` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ClassicalGaussian.lean#L13-L55

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Normalization and literal coordinate products for the proposed classical
density. The actual occupation-space density identity is proved separately. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry

def scalarGaussianDensity (s : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * s)⁻¹ * Real.exp (-‖z‖ ^ 2 / s)

theorem gaussianDensity_eq_prod (n : ℕ) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s y = ∏ r : Fin n, scalarGaussianDensity s (y r) := by
  simp only [gaussianDensity, scalarGaussianDensity, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

theorem gaussianDensity_strictPositive (n : ℕ) {s : ℝ} (hs : 0 < s) (y : Outcome n) :
    0 < gaussianDensity n s y := by
  unfold gaussianDensity
  positivity

theorem classicalDensity_eq_prod (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    classicalDensity n Λ z = ∏ r : Fin n,
      (scalarGaussianDensity (bobVariance Λ) (z.2 r) *
        scalarGaussianDensity (schurVariance Λ)
          (z.1 r - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * z.2 r)) := by
  rw [classicalDensity, gaussianDensity_eq_prod, gaussianDensity_eq_prod,
    ← Finset.prod_mul_distrib]
  rfl

theorem integrable_classicalDensity_fiber (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Integrable (fun x => classicalDensity n Λ (x,y)) volume := by
  exact ((integrable_gaussianDensity n (schurVariance_pos Λ hΛ)).comp_sub_right
    ((conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) • y)).const_mul
      (gaussianDensity n (bobVariance Λ) y)

theorem integral_classicalDensity_fiber (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    (∫ x, classicalDensity n Λ (x,y) ∂volume) = gaussianDensity n (bobVariance Λ) y := by
  simp only [classicalDensity, integral_const_mul, integral_sub_right_eq_self]
  rw [integral_gaussianDensity n (show 0 < schurVariance Λ from schurVariance_pos Λ hΛ), mul_one]

end CVQKD.Components


