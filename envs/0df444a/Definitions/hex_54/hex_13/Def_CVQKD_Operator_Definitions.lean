-- Prove2me | Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
-- name    : CVQKD_Operator_Definitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:52.36387+00:00
-- url     : https://prove2.me/theorems/54135734-4c69-5ea3-81f3-a440ae5cb8c4
-- title:
--   CVQKD definitions for Operator / Definitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.Definitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal objects for the finite-energy operator-domination task. These definitions assert no positivity, integrability, trace, or domination theorem. The reference uses the full normalized coherent vector throughout. Specifically, it provides `coherentRankOne`, `errorBound`, `normalizedMeasure`, `normalizingMass`, `sectorCompression`, `sectorDefect`, `truncatedDomain`, `truncatedMeasure`, `truncatedOperator` (9 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.Definitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Definitions.lean#L16-L56

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

/-! Literal objects for the finite-energy operator-domination task. These
definitions assert no positivity, integrability, trace, or domination theorem.
The reference uses the full normalized coherent vector throughout. -/

noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Exactly AA† ≤ ηI, expressed without an entrywise matrix order. -/
def truncatedDomain (η : ℝ) : Set ParameterMatrix :=
  {A | ((η : ℂ) • (1 : ParameterMatrix) - A * A.conjTranspose).PosSemidef}

/-- The original invariant measure restricted to the literal truncated domain. -/
def truncatedMeasure (n : ℕ) (η : ℝ) : Measure ParameterMatrix :=
  (manuscriptMeasure n).restrict (truncatedDomain η)

/-- Rank one of the original FULL coherent vector; no finite projection occurs. -/
def coherentRankOne (n : ℕ) (A : ParameterMatrix) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  InnerProductSpace.rankOne ℂ (normalizedCoherent n A) (normalizedCoherent n A)

/-- The finite-parameter-domain Bochner integral in the bounded operators.
Its integrability is a theorem obligation, not assumed by this definition. -/
def truncatedOperator (n : ℕ) (η : ℝ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  ∫ A, coherentRankOne n A ∂truncatedMeasure n η

/-- The literal proposed trace, with the unchanged coefficient a_n/12. -/
def normalizingMass (n : ℕ) (η : ℝ) : ℝ :=
  CVQKD.Gaussian.aN n / 12 * (η / (1 - η)) ^ 4

/-- The existing exact scalar-tail error, including its actual beta integral. -/
def errorBound (n K : ℕ) (η : ℝ) : ℝ :=
  CVQKD.Gaussian.Bnk n K * (1 - CVQKD.Gaussian.regularizedBeta n K η)

/-- Probability normalization is a subsequent theorem for n≥4 and 0<η<1. -/
def normalizedMeasure (n : ℕ) (η : ℝ) : Measure ParameterMatrix :=
  (ENNReal.ofReal (normalizingMass n η))⁻¹ • truncatedMeasure n η

/-- Compression to the existing actual pair-generated sector. -/
def sectorCompression (n k : ℕ) (η : ℝ) : pairSector n k →L[ℂ] pairSector n k :=
  (pairSector n k).orthogonalProjectionOnto ∘L truncatedOperator n η ∘L
    (pairSector n k).subtypeL

/-- Finite-dimensional defect only; no global omitted trace-class operator. -/
def sectorDefect (n k : ℕ) (η : ℝ) : pairSector n k →L[ℂ] pairSector n k :=
  1 - sectorCompression n k η

end CVQKD.Operator


