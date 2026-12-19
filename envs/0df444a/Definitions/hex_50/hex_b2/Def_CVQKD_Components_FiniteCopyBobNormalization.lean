-- Prove2me | Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
-- name    : CVQKD_Components_FiniteCopyBobNormalization
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:10.582379+00:00
-- url     : https://prove2.me/theorems/50b29f3e-a75b-5383-89f7-13daabed2f53
-- title:
--   CVQKD definitions for Components / FiniteCopyBobNormalization
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteCopyBobNormalization` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Bob's actual partial optical bra, its probability normalization, and both full-space marginals. The physical Bob amplitude is conjugate(y). Specifically, it provides `finiteCopyBobNormalization_coefficient_sq`, `finiteCopyBobNormalization_pos`, `normalizedFiniteCopyBobVector` (3 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteCopyBobNormalization` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyBobNormalization.lean#L35-L50

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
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
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def normalizedFiniteCopyBobVector (Λ : ParameterMatrix) (y : Outcome n) :
    EveSpace (Occupation (Fin n)) (CanonicalCopy n) :=
  ((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ) • finiteCopyBobVector n Λ y

theorem finiteCopyBobNormalization_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    0 < Real.pi ^ n * gaussianDensity n (bobVariance Λ) y :=
  mul_pos (pow_pos Real.pi_pos n) (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)

theorem finiteCopyBobNormalization_coefficient_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ‖((Real.sqrt (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y))⁻¹ : ℂ)‖ ^ 2 =
      (Real.pi ^ n * gaussianDensity n (bobVariance Λ) y)⁻¹ := by
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [Real.sq_sqrt (finiteCopyBobNormalization_pos n Λ hΛ y).le]

end CVQKD.Components


