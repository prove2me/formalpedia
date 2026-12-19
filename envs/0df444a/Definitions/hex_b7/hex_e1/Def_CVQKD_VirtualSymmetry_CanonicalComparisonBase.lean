-- Prove2me | Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
-- name    : CVQKD_VirtualSymmetry_CanonicalComparisonBase
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:04.615077+00:00
-- url     : https://prove2.me/theorems/b7e18df9-0eab-59b6-805e-4e5254ce0ec3
-- title:
--   CVQKD definitions for VirtualSymmetry / CanonicalComparisonBase
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.CanonicalComparisonBase` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Full coherent-mixture and retained-measurement interfaces used by the canonical Gaussian comparison. The coherent family is never projected. Specifically, it provides `continuous_rankOneHermitian`, `densityIntegral_zero`, `componentDensity_integrable_records`, `componentDensity_positive`, `componentInput_positive`, `recordMeasure_sigmaFinite` (6 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and passive symplectic/unitary invariance layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.CanonicalComparisonBase` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/CanonicalComparisonBase.lean#L20-L159

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter

namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H G X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [MeasurableSpace X] {μ : Measure X}

theorem continuous_rankOneHermitian : Continuous (rankOneHermitian : H → HermitianTC H) := by
  have h := (continuous_sandwichMap (rankOneHermitian (1 : ℂ))).comp
    (toSpanSingletonLIE ℂ H).continuous
  have he (x : H) : sandwichMap (toSpanSingleton ℂ x) (rankOneHermitian (1 : ℂ)) =
      rankOneHermitian x := by rw [sandwichMap_rankOneHermitian]; simp
  simpa only [Function.comp_def, toSpanSingletonLIE_apply, he] using h

omit [CompleteSpace H] in
@[simp] theorem densityIntegral_zero (μ : Measure X) :
    densityIntegral (fun _ : X => (0 : HermitianTC H)) μ = 0 := by
  apply operator_injective
  simp [densityIntegral, ambientIntegral, operator]
  rfl

end CVQKD.TraceClass.HermitianTC

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

instance recordMeasure_sigmaFinite (n : ℕ) : SigmaFinite (recordMeasure n) :=
  inferInstanceAs (SigmaFinite ((volume : Measure (Outcome n)).prod volume))

theorem componentInput_positive (n : ℕ) (Λ : ParameterMatrix) :
    Positive (componentInput n Λ) := physicalToEve_positive n (rankOneHermitian_positive _)

theorem componentDensity_positive (n : ℕ) (A : Set (Records n))
    (Λ : ParameterMatrix) (z : Records n) : Positive (componentDensity n A Λ z) :=
  acceptedDensity_positive n A (componentInput_positive n Λ) z

theorem componentDensity_integrable_records (n : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (Λ : ParameterMatrix) :
    Integrable (componentDensity n A Λ) (recordMeasure n) :=
  integrable_acceptedDensity n hA (componentInput n Λ)

end CVQKD.VirtualSymmetry


