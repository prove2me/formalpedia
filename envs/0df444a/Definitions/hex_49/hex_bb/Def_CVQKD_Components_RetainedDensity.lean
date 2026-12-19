-- Prove2me | Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
-- name    : CVQKD_Components_RetainedDensity
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:19.028002+00:00
-- url     : https://prove2.me/theorems/49bbeb92-8af4-5644-a1c0-bf26cbb5ded7
-- title:
--   CVQKD definitions for Components / RetainedDensity
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.RetainedDensity` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Identification with the unchanged accepted density after actual optical measurement. The pure Eve vector here conditions on BOTH records; integrating Alice is required before any Bob-conditioned spectral calculation. Specifically, it provides `componentDensity_eq_retainedVector`, `componentDensity_univ_trace`, `componentInput_eq_rankOne`, `rawDensity_componentInput` (4 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.RetainedDensity` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/RetainedDensity.lean#L14-L39

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Identification with the unchanged accepted density after actual optical
measurement. The pure Eve vector here conditions on BOTH records; integrating
Alice is required before any Bob-conditioned spectral calculation. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem componentInput_eq_rankOne (n : ℕ) (Λ : ParameterMatrix) :
    componentInput n Λ = rankOneHermitian (componentVector n Λ) := by
  exact sandwichMap_rankOneHermitian
    (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap (normalizedCoherent n Λ)

theorem rawDensity_componentInput (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    rawDensity n (componentInput n Λ) z =
      ((Real.pi ^ (2 * n))⁻¹ : ℝ) • rankOneHermitian (retainedVector n Λ z) := by
  rw [rawDensity, componentInput_eq_rankOne, sandwichMap_rankOneHermitian]
  rfl

theorem componentDensity_eq_retainedVector (n : ℕ) (Λ : ParameterMatrix)
    (A : Set (Records n)) (z : Records n) :
    componentDensity n A Λ z =
      A.indicator (fun w => ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
        rankOneHermitian (retainedVector n Λ w)) z := by
  change A.indicator (rawDensity n (componentInput n Λ)) z = _
  congr 1
  funext w
  exact rawDensity_componentInput n Λ w

theorem componentDensity_univ_trace (n : ℕ) (Λ : ParameterMatrix) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) =
      ((Real.pi ^ (2 * n))⁻¹ : ℝ) * ‖retainedVector n Λ z‖ ^ 2 := by
  rw [componentDensity_eq_retainedVector]
  simp only [Set.indicator_univ, map_smul, rankOneHermitian_trace, smul_eq_mul]

end CVQKD.Components


