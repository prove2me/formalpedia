-- Prove2me | Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
-- name    : CVQKD_Energy_RecordedTruncation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:07.198436+00:00
-- url     : https://prove2.me/theorems/31f16c4d-6003-572f-973c-9940db58c555
-- title:
--   CVQKD Gaussian definitions for Energy / RecordedTruncation
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.RecordedTruncation` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Specialization to the unchanged honest records X and Y. The established real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume identities. The output is exactly the existing acceptedDensity. Specifically, it provides `measurable_recordAcceptanceWeight`, `recordAcceptanceWeight` (2 declarations in total).
--
--   Mathematically, these definitions belong to the energy-test moment and radial-ball tail estimates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.RecordedTruncation` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/RecordedTruncation.lean#L14-L19

import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Specialization to the unchanged honest records X and Y. The established
real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume
identities. The output is exactly the existing acceptedDensity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def recordAcceptanceWeight (n : ℕ) (A : Set (Records n)) : Amplitudes (ABModes n) → ℝ :=
  fun α => A.indicator (fun _ => 1) ((recordAmplitudeMeasurableEquiv n).symm α)

theorem measurable_recordAcceptanceWeight (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A) :
    Measurable (recordAcceptanceWeight n A) :=
  (measurable_const.indicator hA).comp (recordAmplitudeMeasurableEquiv n).symm.measurable

end CVQKD.Energy


