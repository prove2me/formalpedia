-- Prove2me | Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
-- name    : CVQKD_Discrete_Radial_Pair
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:41:48.933593+00:00
-- url     : https://prove2.me/theorems/02f60d82-5677-5507-af2a-53da5a3e0b7c
-- title:
--   CVQKD definitions for Discrete / Radial / Pair
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Radial.Pair` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `copyRotation`, `radialPair`, `radialPair_homogeneous`, `radialPair_ne_zero` (4 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Radial.Pair` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Pair.lean#L21-L35

import Definitions.hex_24.hex_5f.Def_CVQKD_Discrete_Radial_Polar
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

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

open MvPolynomial

def radialPair (n : ℕ) : MvPolynomial (ABModes n) ℂ :=
  ∑ r : Fin n, MvPolynomial.X (r,0) * MvPolynomial.X (r,1)

theorem radialPair_ne_zero (n : ℕ) (hn : 0 < n) : radialPair n ≠ 0 := by
  intro he
  have hh := congrArg (eval (fun _ => (1:ℂ))) he
  simp [radialPair, hn.ne'] at hh

theorem radialPair_homogeneous (n : ℕ) : (radialPair n).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

def copyRotation (n : ℕ) (U : ModeUnitary n) :=
  Matrix.UnitaryGroup.map_star (abUnitary n U)

end CVQKD.Discrete


