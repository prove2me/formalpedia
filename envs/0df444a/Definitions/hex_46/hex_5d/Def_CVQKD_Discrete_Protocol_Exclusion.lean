-- Prove2me | Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
-- name    : CVQKD_Discrete_Protocol_Exclusion
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:04.310644+00:00
-- url     : https://prove2.me/theorems/465dad82-3874-5fd1-9225-c570fa364572
-- title:
--   CVQKD definitions for Discrete / Protocol / Exclusion
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Exclusion` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Two overlapping rejection criteria, with a single coefficient budget. Specifically, it provides `excluded` (1 declaration in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Exclusion` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Exclusion.lean#L21-L24

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_1d.hex_86.Def_CVQKD_Components_ClassicalLaw
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_21.hex_a2.Def_CVQKD_Heterodyne_GaussianMoments
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Mathlib.MeasureTheory.Group.Prod

/-! Two overlapping rejection criteria, with a single coefficient budget. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ}

open CVQKD.TraceClass CVQKD.Invariant
variable {m l k K : ℕ} {η : ℝ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A component is removed if either of the two exponential tests succeeds.
Both tests may use the same physical acceptance event by their extra field. -/
def excluded (n : ℕ) (A B : OpticalTilt) (P Q u v : ℝ) :=
  A.bad n P u ∪ B.bad n Q v

end CVQKD.Discrete


