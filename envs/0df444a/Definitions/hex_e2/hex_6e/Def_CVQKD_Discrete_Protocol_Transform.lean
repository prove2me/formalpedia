-- Prove2me | Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
-- name    : CVQKD_Discrete_Protocol_Transform
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:11.215859+00:00
-- url     : https://prove2.me/theorems/e26ecc30-5f38-5051-933a-544089f3cf0f
-- title:
--   CVQKD definitions for Discrete / Protocol / Transform
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Transform` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. An exact identity of retained vectors for the affine change of variables. The common phase is kept until after superposition. Specifically, it provides `gaussian`, `multiplier`, `phase`, `rescale` (4 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Transform` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Transform.lean#L19-L66

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An exact identity of retained vectors for the affine change of variables.
The common phase is kept until after superposition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)

def OpticalTilt.rescale (z : Records n) : Records n := (T.u • z.1, T.v • z.2)

def OpticalTilt.phase (z : Records n) : ℂ :=
  ((-T.s * (T.h * ‖z.1‖^2 + ‖z.2‖^2) / 2 : ℝ) : ℂ) +
    ↑T.s * ↑T.a * inner ℂ z.1 z.2

def OpticalTilt.multiplier (z : Records n) : ℂ :=
  (↑(T.u*T.v) : ℂ)^n * Complex.exp (T.phase (T.rescale z))

theorem OpticalTilt.gaussian (z : Records n) (β : Amplitudes (ABModes n)) :
    -‖fullAmplitude n (recordAmplitude n z.1 z.2) β‖ ^ 2 / 2 =
      -T.s * (T.h * ‖(T.rescale z).1‖^2 + ‖(T.rescale z).2‖^2) / 2 +
      -‖fullAmplitude n (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β‖ ^ 2 / 2 := by
  simp only [fullAmplitude_norm_sq, recordAmplitude_norm_sq, OpticalTilt.rescale, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (‖z.1‖^2 / 2) * T.hp + (‖z.2‖^2 / 2) * T.hq

end CVQKD.Discrete


