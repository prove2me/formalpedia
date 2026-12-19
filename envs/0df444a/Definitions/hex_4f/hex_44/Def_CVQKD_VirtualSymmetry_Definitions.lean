-- Prove2me | Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
-- name    : CVQKD_VirtualSymmetry_Definitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:26:46.733796+00:00
-- url     : https://prove2.me/theorems/4f445c9c-4122-5aad-b8de-c13d652dddeb
-- title:
--   CVQKD definitions for VirtualSymmetry / Definitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.Definitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal data and endpoint for cutoff-input virtual symmetry. These definitions make no proof claim. Component certificates are the intentional analytic hypotheses; optical covariance, compression and recovery identities are absent from the assumptions and must be proved by the reduction. Specifically, it provides `CanonicalCopy`, `Records`, `componentDensity`, `componentInput`, `recordMeasure` (5 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and passive symplectic/unitary invariance layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.Definitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/Definitions.lean#L18-L34

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal data and endpoint for cutoff-input virtual symmetry. These
definitions make no proof claim. Component certificates are the intentional
analytic hypotheses; optical covariance, compression and recovery identities
are absent from the assumptions and must be proved by the reduction. -/
noncomputable section
open scoped BigOperators ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

abbrev Records (n : ℕ) := Outcome n × Outcome n
abbrev CanonicalCopy (n : ℕ) := Space (ABModes n)

def recordMeasure (n : ℕ) : Measure (Records n) :=
  (volume : Measure (Outcome n)).prod volume

/-- The unchanged FULL normalized SU(2,2) family, merely regrouped as
AB tensor its full canonical copy; no photon projection occurs here. -/
def componentInput (n : ℕ) (Λ : ParameterMatrix) :
    HermitianTC (EveSpace (Occupation (ABModes n)) (CanonicalCopy n)) :=
  physicalToEve n (rankOneHermitian (normalizedCoherent n Λ))

def componentDensity (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix) :
    Records n → HermitianTC (CanonicalCopy n) := acceptedDensity n A (componentInput n Λ)

end CVQKD.VirtualSymmetry


