-- Prove2me | Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
-- name    : CVQKD_Discrete_Recovery_Profile
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:15.421392+00:00
-- url     : https://prove2.me/theorems/8b14c944-b4c3-55b2-bfdc-c05fe7e964b1
-- title:
--   CVQKD definitions for Discrete / Recovery / Profile
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.Profile` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Charges and acceptance are evaluated on the original samples. The additional measurable test can include, for example, energy constraints. Specifically, it provides `ScoreTest`, `DiskBound`, `accepted`, `cost`, `exponent`, `hit`, `price`, `profile` (8 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.Profile` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Profile.lean#L15-L51

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Charges and acceptance are evaluated on the original samples. The
additional measurable test can include, for example, energy constraints. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m l : ℕ}

structure ScoreTest (n m l : ℕ) where
  q : Fin m → ℂ
  h : ℝ
  a : ℝ
  τ : ℝ
  cap : ℝ
  base : ℝ
  radius : Fin l → ℝ
  inc : Fin l → ℝ
  count : Fin l → ℕ
  nonneg : ∀ k, 0 ≤ inc k
  extra : (Fin n → Fin m) → Set (Outcome n)
  measurable_extra : ∀ r, MeasurableSet (extra r)

namespace ScoreTest
variable (T : ScoreTest n m l)

def hit (k : Fin l) (z : ℂ) : ℝ := if T.radius k < ‖z‖ then 1 else 0

def price (z : ℂ) : ℝ := T.base + ∑ k, T.inc k * T.hit k z

def profile (y : Outcome n) : Prop :=
  (∀ i, ‖y i‖ ≤ T.cap) ∧ ∀ k, ∑ i, T.hit k (y i) ≤ (T.count k : ℝ)

def cost : ℝ := n * T.base + ∑ k, T.inc k * T.count k

def exponent (s : ℝ) : ℝ := s * (n * T.τ) + T.cost

def accepted (r : Fin n → Fin m) : Set (Outcome n) :=
  {y | T.profile y ∧ (∑ i, opticalScore T.h T.a (T.q (r i)) (y i)) ≤ n * T.τ ∧
    y ∈ T.extra r}

/-- The only comparison test is on a finite matrix at a single Bob outcome. -/
def DiskBound (s : ℝ) (L : Levels m →L[ℂ] Levels m) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ T.cap →
    ‖(phasedMap s T.h T.a z T.q L).comp (scoreFactor m s T.h T.a z)‖ ^ 2 ≤
      Real.exp (T.price z)

end ScoreTest

end CVQKD.Discrete


