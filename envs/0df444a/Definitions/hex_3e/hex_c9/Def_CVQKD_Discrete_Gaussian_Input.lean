-- Prove2me | Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
-- name    : CVQKD_Discrete_Gaussian_Input
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:06.62514+00:00
-- url     : https://prove2.me/theorems/3ec9abbd-c564-5627-8bb4-157a39fe7fde
-- title:
--   CVQKD definitions for Discrete / Gaussian / Input
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Gaussian.Input` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `bobAmplitude`, `bobFilter`, `scaled_marginal_positive` (3 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Gaussian.Input` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Input.lean#L28-L65

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)

/-- Alice occupation columns of the normalized, conditional pure state
in the original Gaussian purification. -/
def bobAmplitude (n : ℕ) (Λ : ParameterMatrix) (y : Outcome n) :=
  amplitude (normalizedFiniteCopyBobVector n Λ y)

variable (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hn hΛ hR

theorem scaled_marginal_positive :
    (R • operator (eveMarginal n Λ)).IsPositive := by
  rw [← map_smul]
  exact (eveMarginal_positive n hn Λ hΛ).smul hR.le

def bobFilter (hn : 0 < n) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hR : 0 < R)
    (y : Outcome n) :=
  jointAmplitude (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)

end CVQKD.Discrete


