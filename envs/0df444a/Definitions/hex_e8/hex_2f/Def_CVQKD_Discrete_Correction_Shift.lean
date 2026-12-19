-- Prove2me | Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
-- name    : CVQKD_Discrete_Correction_Shift
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:27.005294+00:00
-- url     : https://prove2.me/theorems/e82f3b45-72f6-5341-ba14-ac2fd1b4ad11
-- title:
--   CVQKD definitions for Discrete / Correction / Shift
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Correction.Shift` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `condRatio`, `modeGap`, `modeGap_pos`, `optShift` (4 declarations in total).
--
--   Mathematically, these definitions belong to the enclosing-interval endpoint bounds converting interval tests into exact covariance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Correction.Shift` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Shift.lean#L19-L28

import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def modeGap (a b u : ℝ) := 1-a+a*(1-b)*u

def condRatio (a b u : ℝ) := a*(1-u)/(1-a*b*u)

def optShift (a b : ℝ) (w : ℂ) := w * ↑((1-a*b) / modeGap a b (‖w‖^2))

theorem modeGap_pos {a b u : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1) (hu : 0 ≤ u) :
    0 < modeGap a b u :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ha') (mul_nonneg (mul_nonneg ha
    (sub_nonneg.mpr hb'.le)) hu)

end CVQKD.Discrete


