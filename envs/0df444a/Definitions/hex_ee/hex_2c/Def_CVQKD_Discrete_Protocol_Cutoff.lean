-- Prove2me | Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
-- name    : CVQKD_Discrete_Protocol_Cutoff
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:19.891095+00:00
-- url     : https://prove2.me/theorems/ee2c1f42-f8e4-598b-bc9b-d7c148732c63
-- title:
--   CVQKD definitions for Discrete / Protocol / Cutoff
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Cutoff` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `dataField`, `sample_integral`, `sourceInput`, `source_positive` (4 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Cutoff` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Cutoff.lean#L22-L42

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem sample_integral (f : Sample n m → ℝ) (hf : Integrable f (sampleMeasure n m)) :
    (∫ z, f z ∂sampleMeasure n m) = ∑ r : Words n m, ∫ y, (Real.pi ^ n)⁻¹ * f (y,r) := by
  rw [sampleMeasure, integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top] at hf
  rw [sampleMeasure,integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_prod_symm _ hf, integral_count, Finset.mul_sum,inv_pow]
  simp_rw [integral_const_mul]

variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)

def sourceInput : HermitianTC (Joint n E) :=
  ofPositive (attacked C M N) (attacked_positive C M N)

theorem source_positive : Positive (sourceInput C M N) := attacked_positive C M N

def dataField (z : Sample n m) : HermitianTC E :=
  readDensity T (samplingMap C M) z (sourceInput C M N)

end CVQKD.Discrete


