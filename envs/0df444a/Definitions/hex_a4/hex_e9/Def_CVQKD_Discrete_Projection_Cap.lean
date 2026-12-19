-- Prove2me | Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
-- name    : CVQKD_Discrete_Projection_Cap
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:55.723205+00:00
-- url     : https://prove2.me/theorems/a4e98752-085e-51f9-a326-0550d2bf2a84
-- title:
--   CVQKD definitions for Discrete / Projection / Cap
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Projection.Cap` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `capped`, `capped_eq`, `capped_integrable`, `capped_mass`, `totalTrace` (5 declarations in total).
--
--   Mathematically, these definitions belong to the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Projection.Cap` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Cap.lean#L21-L38

import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def totalTrace (μ : Measure X) (x : X → HermitianTC H) := ∫ z, realTrace (x z) ∂μ

def capped (μ : Measure X) (x : X → HermitianTC H) (z : X) :=
  (shrink (totalTrace μ x))^2 • x z

variable {x y d : X → HermitianTC H}

theorem capped_integrable (hx : Integrable x μ) : Integrable (capped μ x) μ :=
  hx.smul ((shrink (totalTrace μ x))^2)

theorem capped_mass (x : X → HermitianTC H) (μ : Measure X) :
    totalTrace μ (capped μ x) ≤ 1 := by
  simp only [totalTrace,capped,map_smul,smul_eq_mul,integral_const_mul]
  exact shrink_mass _

theorem capped_eq (h : totalTrace μ x ≤ 1) : capped μ x = x := by
  funext z
  rw [capped,shrink_id h,one_pow,one_smul]

end CVQKD.Discrete


