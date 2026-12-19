-- Prove2me | Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
-- name    : CVQKD_Discrete_Recovery_Integrated
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:36.222065+00:00
-- url     : https://prove2.me/theorems/bac8f5c6-ec3b-5e4d-af82-33f54fcafa26
-- title:
--   CVQKD definitions for Discrete / Recovery / Integrated
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.Integrated` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The retained probabilities are computed by the diagonal blocks of the instrument. After the disk charge and rotation, all flags are evaluated on the same unprojected continuous vector. Specifically, it provides `branchDensity`, `continuous_sampleVector`, `retainedDensity`, `retainedMass`, `sampleVector`, `sum_upperDensity` (6 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.Integrated` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Integrated.lean#L22-L91

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The retained probabilities are computed by the diagonal blocks of the
instrument. After the disk charge and rotation, all flags are evaluated on
the same unprojected continuous vector. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- A flag controls the optical bra on its own output block. -/
def sampleVector (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (ψ : Joint n H) (r : Fin n → Fin m) (y : Outcome n) : H :=
  eveBra (abAction n U (recordSample L r y)) ψ

theorem continuous_sampleVector (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (ψ : Joint n H) (r : Fin n → Fin m) : Continuous (sampleVector L U ψ r) :=
  (continuous_eveBra.comp ((abAction n U).continuous.comp
    (continuous_recordSample L r))).clm_apply continuous_const

def retainedDensity (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H)
    (y : Outcome n) : ℝ :=
  ∑ j, ∑ r, (T.accepted r).indicator
    (fun z => (trace (branchState Φ j (sampleVector L (U j) ψ r z))).re) y

def retainedMass (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H) : ℝ :=
  (Real.pi⁻¹) ^ n * ∫ y, retainedDensity T L Φ U ψ y

def branchDensity (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) (y : Outcome n) : ℝ≥0∞ :=
  ∑ r, (T.accepted r).indicator (fun z => mass (R (sampleVector L U ψ r z))) y

theorem sum_upperDensity {s h a : ℝ} (ψ : Joint n H)
    (R : J → H →L[ℂ] H) (hR : ∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2)
    (z : Outcome n × Outcome n) :
    ∑ j, upperDensity s h a ψ (R j) z =
      upperDensity s h a ψ (ContinuousLinearMap.id ℂ H) z := by
  unfold upperDensity mass
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hR]
  rfl

end CVQKD.Discrete


