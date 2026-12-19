-- Prove2me | Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
-- name    : CVQKD_Discrete_Protocol_Transfer
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:44.133992+00:00
-- url     : https://prove2.me/theorems/adfe533b-7b9b-5e87-9030-1fb5ebbd7342
-- title:
--   CVQKD definitions for Discrete / Protocol / Transfer
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Transfer` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The full physical bad-score estimate for any measurable part of the compact coherent resolution. The coefficient norm remains local. Specifically, it provides `bad`, `measurable_bad`, `piece`, `scoreTilt` (4 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Transfer` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Transfer.lean#L28-L68

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)

open CVQKD.TraceClass

def OpticalTilt.bad (n : ℕ) (P u : ℝ) : Set ParameterMatrix :=
  {X | Real.exp (P+u) ≤ T.J^2 * T.D X^(n-4)}

theorem OpticalTilt.measurable_bad (n : ℕ) (P u : ℝ) : MeasurableSet (T.bad n P u) :=
  measurableSet_le measurable_const (measurable_const.mul (T.D_measurable.pow_const _))

variable {m l K : ℕ} {η : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

def scoreTilt (A : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : A.a ^ 2 ≤ A.h) :
    OpticalTilt := ⟨A.a,A.h,s,ha,hs⟩

def piece (n : ℕ) (η : ℝ) (b : ParameterMatrix → ℂ) (S : Set ParameterMatrix) :=
  ∫ X in S, b X • normalizedCoherent n X ∂truncatedMeasure n η

end CVQKD.Discrete


