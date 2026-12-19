-- Prove2me | Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
-- name    : CVQKD_Discrete_Protocol_Readout
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:57.622313+00:00
-- url     : https://prove2.me/theorems/e9f0ad99-6334-5266-b736-98a1e7a9da1b
-- title:
--   CVQKD definitions for Discrete / Protocol / Readout
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Readout` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Sample`, `cutoffCharge`, `readDensity`, `read_positive`, `readout`, `sampleMeasure`, `unrotated_action` (7 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Readout` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Readout.lean#L20-L73

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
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

/-- Bob volume divided by π^n, times counting measure on Alice's actual word. -/
abbrev Sample (n m : ℕ) := Outcome n × Words n m

def sampleMeasure (n m : ℕ) : Measure (Sample n m) :=
  ENNReal.ofReal ((Real.pi⁻¹)^n) • (volume.prod Measure.count)

def readout (z : Sample n m) : Joint n E →L[ℂ] E :=
  if z.1 ∈ T.accepted z.2 then eveBra (recordSample L z.2 z.1) else 0

def readDensity (z : Sample n m) : HermitianTC (Joint n E) →ₗ[ℝ] HermitianTC E :=
  sandwichMap (readout T L z)

theorem read_positive (z : Sample n m) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ) :
    Positive (readDensity T L z ρ) := sandwichMap_positive _ hp

theorem unrotated_action (x : Space (ABModes n)) : abAction n 1 x = x := by
  change secondQuantization (abUnitary n 1) x = _
  rw [show abUnitary n 1 = 1 from (abRepresentation n).map_one,secondQuantization_one]
  rfl

def cutoffCharge (n K : ℕ) (s P : ℝ) : ℝ :=
  Real.exp P * ((1+s)^(2*n+K+1))⁻¹

end CVQKD.Discrete


