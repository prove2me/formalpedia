-- Prove2me | Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
-- name    : CVQKD_Components_BobLaw
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:39.178897+00:00
-- url     : https://prove2.me/theorems/d136d409-dc94-5e11-8d96-a762c34582c9
-- title:
--   CVQKD definitions for Components / BobLaw
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.BobLaw` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual Bob-only marginal and normalized conditional Eve operators. Alice is integrated out before conditioning; no acceptance probability is divided out. Specifically, it provides `bobConditional`, `bobConditional_trace`, `bobDensity_eq_density_smul_conditional`, `bobDensity_positive`, `bobDensity_trace`, `componentDensity_bobFiber_integrable` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.BobLaw` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/BobLaw.lean#L15-L74

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_1d.hex_86.Def_CVQKD_Components_ClassicalLaw
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Actual Bob-only marginal and normalized conditional Eve operators. Alice
is integrated out before conditioning; no acceptance probability is divided out. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem componentDensity_bobFiber_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Integrable (fun x => componentDensity n Set.univ Λ (x,y)) volume := by
  apply integrable_of_positive_trace
  · simp only [componentDensity, acceptedDensity, Set.indicator_univ]
    apply Continuous.aestronglyMeasurable
    exact (continuous_rawDensity n (componentInput n Λ)).comp
      (continuous_id.prodMk (continuous_const (y := y)))
  · exact Filter.Eventually.of_forall (fun x => componentDensity_positive n Set.univ Λ (x,y))
  · exact (integrable_classicalDensity_fiber n Λ hΛ y).congr
      (Filter.Eventually.of_forall (fun x =>
        (componentDensity_trace_eq_classicalDensity n hn Λ hΛ (x,y)).symm))

theorem bobDensity_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Positive (bobDensity n Λ y) :=
  densityIntegral_positive (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Filter.Eventually.of_forall (fun x => componentDensity_positive n Set.univ Λ (x,y)))

/-- The actual recorded Bob law, pointwise for every outcome and every full
component in the original open matrix ball. -/
theorem bobDensity_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    realTrace (bobDensity n Λ y) = gaussianDensity n (bobVariance Λ) y := by
  rw [bobDensity, densityIntegral_trace (componentDensity_bobFiber_integrable n hn Λ hΛ y)
    (Filter.Eventually.of_forall (fun x => componentDensity_positive n Set.univ Λ (x,y)))]
  simp_rw [componentDensity_trace_eq_classicalDensity n hn Λ hΛ]
  exact integral_classicalDensity_fiber n Λ hΛ y

/-- The actual normalized Eve state conditioned on Bob alone. The input is
unrestricted by acceptance, and the positive outcome density is proved below. -/
def bobConditional (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :
    HermitianTC (CanonicalCopy n) :=
  (gaussianDensity n (bobVariance Λ) y)⁻¹ • bobDensity n Λ y

theorem bobConditional_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    realTrace (bobConditional n Λ y) = 1 := by
  rw [bobConditional, map_smul, bobDensity_trace n hn Λ hΛ, smul_eq_mul, inv_mul_cancel₀]
  exact (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y).ne'

theorem bobDensity_eq_density_smul_conditional (n : ℕ) (_hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    bobDensity n Λ y = gaussianDensity n (bobVariance Λ) y • bobConditional n Λ y := by
  rw [bobConditional, smul_smul, mul_inv_cancel₀, one_smul]
  exact (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y).ne'

end CVQKD.Components


