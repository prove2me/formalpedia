-- Prove2me | Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
-- name    : Kyprianou_Ch08_StorageSkorokhodCore
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T12:28:24.570692+00:00
-- url     : https://prove2.me/theorems/8fefd29d-59bb-5a5f-89c9-548d8e446835
-- title:
--   Deterministic two-sided Skorokhod iteration for the repaired capped store
-- statement:
--   For a real càdlàg input already inside the capacity band on negative times, define the alternating running-supremum updates of the upper and lower regulators, their pointwise limits, and the deterministic fixed-point equations and finite-horizon iteration bounds.
-- source:
--   Adapted from public Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d to AvramDividend.BailOut.double_barrier_exists_pos. Kyprianou (2006), Exercise 8.11(iii).

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Instances.Real.Lemmas

/-! Canonical two-sided Skorokhod iteration on real time.

The definitions are extracted from the public Prove2Me Lean proof of
`AvramDividend.BailOut.double_barrier_exists_pos` (accepted submission
240e94d6-648d-401d-ab3e-e97ea0c4d17d). They use no filtration, probability
measure, Lévy assumption, or jump-sign convention. -/

set_option autoImplicit false

open Set Filter Topology
open scoped Topology

namespace Kyprianou.Ch08.StorageV2.DeterministicConstruction

noncomputable def rsup (h : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ s : Iic t, h s

def Super (y : ℝ → ℝ) (a T : ℝ) : Prop :=
  ∃ L R : ℝ → ℝ, Monotone L ∧ Monotone R ∧ (∀ s, 0 ≤ L s) ∧ (∀ s, 0 ≤ R s) ∧
    ∀ s ≤ T, y s - a ≤ L s - R s ∧ L s - R s ≤ y s

noncomputable def updL (y : ℝ → ℝ) (a : ℝ) (R : ℝ → ℝ) : ℝ → ℝ :=
  rsup (fun s => max 0 (y s + R s - a))

noncomputable def updR (y : ℝ → ℝ) (L : ℝ → ℝ) : ℝ → ℝ :=
  rsup (fun s => max 0 (L s - y s))

noncomputable def iter (y : ℝ → ℝ) (a : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => 0, updR y (fun _ => 0))
  | n + 1 => (updL y a (iter y a n).2, updR y (updL y a (iter y a n).2))

structure PathHyp (y : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  rc : ∀ t, ContinuousWithinAt y (Ici t) t
  ll : ∀ t, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l)
  neg : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a

noncomputable def Lst (y : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ := ⨆ n, (iter y a n).1 t
/-- the limit injection regulator -/
noncomputable def Rst (y : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ := ⨆ n, (iter y a n).2 t


structure FP (y : ℝ → ℝ) (a : ℝ) (F G : ℝ → ℝ) : Prop where
  hF : ∀ t, F t = rsup (fun s => max 0 (y s + G s - a)) t
  hG : ∀ t, G t = rsup (fun s => max 0 (F s - y s)) t
  bF : ∀ t, ∃ c, ∀ s ≤ t, max 0 (y s + G s - a) ≤ c
  bG : ∀ t, ∃ c, ∀ s ≤ t, max 0 (F s - y s) ≤ c

/-- Fixed-point construction bounds certified against two nonnegative monotone
majorants on a finite horizon. -/
def IterBounds (y : ℝ → ℝ) (a T : ℝ) : Prop :=
  ∃ L' R' : ℝ → ℝ, Monotone L' ∧ Monotone R' ∧
    (∀ n, ∀ t ≤ T, (0 ≤ (iter y a n).1 t ∧ (iter y a n).1 t ≤ L' t) ∧
      (0 ≤ (iter y a n).2 t ∧ (iter y a n).2 t ≤ R' t)) ∧
    (∀ s ≤ T, y s - a ≤ L' s - R' s ∧ L' s - R' s ≤ y s) ∧
    (∀ s, 0 ≤ L' s) ∧ (∀ s, 0 ≤ R' s)

end Kyprianou.Ch08.StorageV2.DeterministicConstruction


