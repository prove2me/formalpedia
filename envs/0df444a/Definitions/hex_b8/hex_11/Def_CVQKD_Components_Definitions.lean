-- Prove2me | Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
-- name    : CVQKD_Components_Definitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:27:43.987183+00:00
-- url     : https://prove2.me/theorems/b811f3fa-1cb4-57a8-86b4-fc6e36e2eaa9
-- title:
--   CVQKD definitions for Components / Definitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.Definitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal data for the actual Gaussian component calculation. These definitions do not assert a Gaussian law, a thermal spectrum, or certificate existence. Specifically, it provides `aliceVariance`, `bobDensity`, `bobVariance`, `componentVector`, `crossCovariance`, `eveMarginal`, `leftCovariance`, `opticalCoupling`, `opticalGaussianAmplitude`, `recordedCorrelation`, and 2 further auxiliary declarations (12 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.Definitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/Definitions.lean#L13-L58

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal data for the actual Gaussian component calculation. These definitions
do not assert a Gaussian law, a thermal spectrum, or certificate existence. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The quadratic optical bra evaluation in the original two physical banks. -/
def opticalCoupling (n : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) : ℂ :=
  ∑ r : Fin n, ∑ i : Fin 2, ∑ j : Fin 2,
    Λ i j * conj (α (Sum.inl (r,i))) * conj (α (Sum.inr (r,j)))

/-- Candidate scalar value of the actual full optical overlap. -/
def opticalGaussianAmplitude (n : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) : ℂ :=
  (coherentPrefactor n Λ : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) *
    Complex.exp (opticalCoupling n Λ α)

/-- The original full coherent ket after the existing AB/copy regrouping. -/
def componentVector (n : ℕ) (Λ : ParameterMatrix) :=
  physicalEveEquiv n (normalizedCoherent n Λ)

/-- Actual unnormalized Eve vector after measuring BOTH honest records.
This is not the Eve state conditioned on Bob alone. -/
def retainedVector (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (componentVector n Λ)

/-- Actual unrestricted Bob/Eve density, integrating Alice but retaining Eve. -/
def bobDensity (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :
    HermitianTC (CanonicalCopy n) :=
  densityIntegral (fun x => componentDensity n Set.univ Λ (x,y)) volume

/-- Actual unrestricted Eve marginal, using the genuine density integral. -/
def eveMarginal (n : ℕ) (Λ : ParameterMatrix) : HermitianTC (CanonicalCopy n) :=
  densityIntegral (bobDensity n Λ) volume

/-- Finite matrix expressions; identification with actual moments is a theorem
to be proved, not part of these definitions. -/
def leftCovariance (Λ : ParameterMatrix) : ParameterMatrix :=
  (1 - Λ * Λ.conjTranspose)⁻¹

def rightCovariance (Λ : ParameterMatrix) : ParameterMatrix :=
  (1 - Λ.conjTranspose * Λ)⁻¹

def crossCovariance (Λ : ParameterMatrix) : ParameterMatrix := leftCovariance Λ * Λ

def aliceVariance (Λ : ParameterMatrix) : ℝ := (leftCovariance Λ 0 0).re

def bobVariance (Λ : ParameterMatrix) : ℝ := (rightCovariance Λ 0 0).re

/-- Convention fixed by the empirical X-dagger-Y, namely E[conj(X)Y]. -/
def recordedCorrelation (Λ : ParameterMatrix) : ℂ := conj (crossCovariance Λ 0 0)

end CVQKD.Components


