-- Prove2me | Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
-- name    : CVQKD_Components_MarginalFields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:10.422758+00:00
-- url     : https://prove2.me/theorems/e5185e25-4fd4-54f2-b822-54f35a5427cc
-- title:
--   CVQKD definitions for Components / MarginalFields
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.MarginalFields` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual unrestricted Bob/Eve marginals, in the genuine trace norm. Single-component facts hold at every valid parameter and every record. Joint facts use the original normalized parameter measure for n at least 4. Specifically, it provides `bobDensity_aestronglyMeasurable`, `bobDensity_integrable`, `eveMarginal_positive`, `eveMarginal_trace` (4 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.MarginalFields` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/MarginalFields.lean#L15-L66

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Actual unrestricted Bob/Eve marginals, in the genuine trace norm.
Single-component facts hold at every valid parameter and every record.
Joint facts use the original normalized parameter measure for n at least 4. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Operator CVQKD.Resolution CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem bobDensity_aestronglyMeasurable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    AEStronglyMeasurable (bobDensity n Λ) volume := by
  apply aestronglyMeasurable_densityIntegral_right
    (f := fun z : Outcome n × Outcome n => componentDensity n Set.univ Λ (z.2,z.1))
  · exact (componentDensity_integrable_records n MeasurableSet.univ Λ).aestronglyMeasurable.prod_swap
  · exact Eventually.of_forall (componentDensity_bobFiber_integrable n hn Λ hΛ)
  · exact Eventually.of_forall fun y => Eventually.of_forall fun x =>
      componentDensity_positive n Set.univ Λ (x,y)

theorem bobDensity_integrable (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    Integrable (bobDensity n Λ) volume := by
  apply integrable_of_positive_trace (bobDensity_aestronglyMeasurable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))
  exact (integrable_gaussianDensity n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))).congr
      (Eventually.of_forall fun y => (bobDensity_trace n hn Λ hΛ y).symm)

theorem eveMarginal_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    Positive (eveMarginal n Λ) :=
  densityIntegral_positive (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))

theorem eveMarginal_trace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    realTrace (eveMarginal n Λ) = 1 := by
  rw [eveMarginal, densityIntegral_trace (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ))]
  simp_rw [bobDensity_trace n hn Λ hΛ]
  exact integral_gaussianDensity n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))

end CVQKD.Components


