-- Prove2me | Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
-- name    : CVQKD_Components_OneCopyConditionalKernel
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:05.260916+00:00
-- url     : https://prove2.me/theorems/621c70bc-a64a-577a-83cc-a9fa17d530be
-- title:
--   CVQKD definitions for Components / OneCopyConditionalKernel
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneCopyConditionalKernel` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Identification of the actual one-copy conditional Alice operator from its full coherent kernel. The covariance and recorded-correlation conventions are the existing ones; the Bob record enters physically as conjugate(y). Specifically, it provides `bobNormalization_inverse`, `conditionalDisplacement`, `conditionalDisplacement_eq_precision`, `conditionalRatio`, `conditionalRatio_eq_precision`, `conditionalRatio_lt_one`, `conditionalRatio_nonneg` (7 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneCopyConditionalKernel` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditionalKernel.lean#L14-L43

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Identification of the actual one-copy conditional Alice operator from its
full coherent kernel. The covariance and recorded-correlation conventions are
the existing ones; the Bob record enters physically as conjugate(y). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def conditionalRatio (Λ : ParameterMatrix) : ℝ := 1 - 1 / schurVariance Λ

def conditionalDisplacement (Λ : ParameterMatrix) (y : Outcome 1) : ℂ :=
  conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ) * y 0

theorem conditionalRatio_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 ≤ conditionalRatio Λ := by
  unfold conditionalRatio
  exact sub_nonneg.mpr ((div_le_one (schurVariance_pos Λ hΛ)).mpr (schurVariance_one_le Λ hΛ))

theorem conditionalRatio_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : conditionalRatio Λ < 1 := by
  unfold conditionalRatio
  exact sub_lt_self _ (div_pos (by norm_num : (0 : ℝ) < 1) (schurVariance_pos Λ hΛ))

theorem conditionalRatio_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : conditionalRatio Λ = 1 - alicePrecision Λ := by
  rw [conditionalRatio, schurVariance_eq_inv_alicePrecision Λ hΛ]
  simp

theorem conditionalDisplacement_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    conditionalDisplacement Λ y = precisionCorrelation Λ / (alicePrecision Λ : ℂ) * y 0 := by
  rw [conditionalDisplacement, conditionalShift_eq_precision Λ hΛ]

theorem bobNormalization_inverse (Λ : ParameterMatrix) (y : Outcome 1) :
    (Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ =
      bobVariance Λ * Real.exp (‖y‖ ^ 2 / bobVariance Λ) := by
  simp only [gaussianDensity, pow_one, mul_inv_rev, inv_inv, ← Real.exp_neg, neg_div, neg_neg]
  field_simp [Real.pi_ne_zero]

end CVQKD.Components


