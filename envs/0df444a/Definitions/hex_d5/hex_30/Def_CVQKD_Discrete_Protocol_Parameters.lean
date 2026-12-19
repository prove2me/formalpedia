-- Prove2me | Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
-- name    : CVQKD_Discrete_Protocol_Parameters
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:04:28.122871+00:00
-- url     : https://prove2.me/theorems/d530629f-86c7-5c77-9808-64414e1e05e7
-- title:
--   CVQKD definitions for Discrete / Protocol / Parameters
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Parameters` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Tests`, `bob_matrix`, `energy_eq`, `q`, `removed` (5 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Parameters` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Parameters.lean#L18-L64

import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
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
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Explicit tests on the same classical record. Each can include the
other constraints through its measurable extra event. -/
structure Tests (n m : ℕ) (C : Constellation m) (M : Mixing m) where
  l : ℕ
  k : ℕ
  g : ℕ
  score : ScoreTest n m l
  bob : ScoreTest n m k
  energy : ScoreTest n m g
  s : ℝ
  t : ℝ
  r : ℝ
  hs : 0 ≤ s
  ht : 0 ≤ t
  hr : 0 ≤ r
  matrix : score.a^2 ≤ score.h
  bob_zero : bob.a = 0
  bob_only : bob.h = 0
  energy_zero : energy.a = 0
  energy_one : energy.h = 1
  bob_pass : ∀ i, score.accepted i ⊆ bob.accepted i
  energy_pass : ∀ i, score.accepted i = energy.accepted i
  score_disk : score.DiskBound s (samplingMap C M)
  bob_disk : bob.DiskBound t (samplingMap C M)
  energy_disk : energy.DiskBound r (samplingMap C M)

variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M)

theorem Tests.bob_matrix : P.bob.a ^ 2 ≤ P.bob.h := by
  rw [P.bob_zero,P.bob_only]
  norm_num

def Tests.removed (u v : ℝ) :=
  excluded n (scoreTilt P.score P.hs P.matrix) (scoreTilt P.bob P.ht P.bob_matrix)
    (P.score.exponent P.s) (P.bob.exponent P.t) u v

def Tests.q (K : ℕ) := cutoffCharge n K P.r (P.energy.exponent P.r)

theorem Tests.energy_eq (z : Sample n m) :
    readDensity (E := E) P.score (samplingMap C M) z =
      readDensity P.energy (samplingMap C M) z := by
  simp only [readDensity,readout,P.energy_pass]

end CVQKD.Discrete


