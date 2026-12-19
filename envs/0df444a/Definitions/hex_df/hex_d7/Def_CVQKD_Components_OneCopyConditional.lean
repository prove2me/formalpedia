-- Prove2me | Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
-- name    : CVQKD_Components_OneCopyConditional
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:17.189839+00:00
-- url     : https://prove2.me/theorems/dfd7fc9e-d96b-5c5a-8fe2-5b025371a4e9
-- title:
--   CVQKD definitions for Components / OneCopyConditional
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneCopyConditional` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Bob's actual partial optical bra, its probability normalization, and both full-space marginals. The physical Bob amplitude is conjugate(y). Specifically, it provides `actualAliceGivenBob`, `bobNormalization_coefficient_sq`, `bobNormalization_pos`, `normalizedOneCopyBobVector` (4 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneCopyConditional` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditional.lean#L35-L69

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def normalizedOneCopyBobVector (Λ : ParameterMatrix) (y : Outcome 1) :
    EveSpace (Occupation (Fin 1)) (CanonicalCopy 1) :=
  ((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) y))⁻¹ : ℂ) • oneCopyBobVector Λ y

theorem bobNormalization_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    0 < Real.pi * gaussianDensity 1 (bobVariance Λ) y :=
  mul_pos Real.pi_pos (gaussianDensity_strictPositive 1
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

theorem bobNormalization_coefficient_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    ‖((Real.sqrt (Real.pi * gaussianDensity 1 (bobVariance Λ) y))⁻¹ : ℂ)‖ ^ 2 =
      (Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [Real.sq_sqrt (bobNormalization_pos Λ hΛ y).le]

def actualAliceGivenBob (Λ : ParameterMatrix) (y : Outcome 1) : HermitianTC (Space (Fin 1)) :=
  pureHonestMarginal (normalizedOneCopyBobVector Λ y)

end CVQKD.Components


