-- Prove2me | Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
-- name    : CVQKD_Discrete_Protocol_Attenuation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:36.71387+00:00
-- url     : https://prove2.me/theorems/02b667a4-d33e-5ef5-ac7a-eea03e78d734
-- title:
--   CVQKD definitions for Discrete / Protocol / Attenuation
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Attenuation` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Energy tilt on an arbitrary joint vector, diagonal in the physical photon number. Specifically, it provides `attenuate`, `energyTilt`, `energy_scale` (3 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Attenuation` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Attenuation.lean#L22-L36

import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

/-! Energy tilt on an arbitrary joint vector, diagonal in the physical photon number. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ}

open CVQKD.Energy CVQKD.Invariant CVQKD.Parallel.SourceReplacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {s r : ℝ}

def energyTilt (hs : 0 ≤ s) : OpticalTilt := ⟨0,1,s,by norm_num,hs⟩

theorem energy_scale (hs : 0 ≤ s) :
    (energyTilt hs).u = (energyTilt hs).v ∧ (energyTilt hs).u ≤ 1 := by
  constructor
  · simp [OpticalTilt.u, OpticalTilt.v, energyTilt]
  · have h := (energyTilt hs).hp
    change (energyTilt hs).u ^ 2 * (1 + s*1) = 1 at h
    nlinarith [mul_nonneg (sq_nonneg (energyTilt hs).u) hs]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
def attenuate (hr : 0 ≤ r) (hr1 : r ≤ 1) (ψ : Joint n E) : Joint n E :=
  ⟨fun d => ((r : ℂ) ^ d.degree) • ψ d, (lp.memℓp ψ).mono' (fun d => by
    rw [norm_smul, norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hr1))⟩

end CVQKD.Discrete


