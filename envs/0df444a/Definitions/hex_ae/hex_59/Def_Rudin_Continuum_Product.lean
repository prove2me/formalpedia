-- Prove2me | Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
-- name    : Rudin_Continuum_Product
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:41.368574+00:00
-- url     : https://prove2.me/theorems/ae590926-68a3-5f70-9e3e-d546518ae10a
-- title:
--   Runs, the step from stage n+1 to n, and I in coordinates
-- statement:
--   Defines the two runs $[1, m]$ and $[m+1, L-1]$ of a strip with middle link $m$ (`Good`, `InRun`); the numbers of a step ($N \ge 6$ lane squares per link, start $u = mN + 1$, turn $k = (L - 1 - m)N$, `StepNum`); the step map from stage $n+1$ to stage $n$ (`stepOf`); stage $s + d$ in the coordinates of stage $s$ (`approx`); $I$ in the coordinates of stage $s$ (`Islice`); and the set of heights $H_U$ of a section, with $I$ over the links of $U$ equal to $[i, j+1] \times H_U$ in coordinates (`heights`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean

import Mathlib
import Definitions.hex_d7.hex_02.Def_Rudin_Continuum_Separation

open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

/-- `x` lies in one of the two runs `[1, m]`, `[m + 1, L - 1]`. -/
def Good (L m : ℕ) (x : ℝ) : Prop :=
  x ∈ Icc (1 : ℝ) m ∨ x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)

/-- `x` and `x'` lie in the same run. -/
def InRun (L m : ℕ) (x x' : ℝ) : Prop :=
  (x ∈ Icc (1 : ℝ) m ∧ x' ∈ Icc (1 : ℝ) m) ∨
    (x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) ∧ x' ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1))

/-- The numbers of a step: `N ≥ 6` lane squares per link, the outgoing lane starts at
`u = m N + 1` and turns at `k = (L - 1 - m) N`; the new chain has length `u + 2 k` and middle
link `k`. -/
structure StepNum (N u k L m L' m' : ℕ) : Prop where
  six_le : 6 ≤ N
  hu : (u : ℝ) = m * N + 1
  hk : (k : ℝ) = ((L : ℝ) - 1 - m) * N
  hmL : m + 2 ≤ L
  hL' : L' = u + 2 * k
  hm' : m' = k

theorem IsStep.stepNum {L m L' m' : ℕ} {M : ℝ × ℝ → ℝ × ℝ} (h : IsStep L m L' m' M)
    (hmL : m + 2 ≤ L) : ∃ N u k, StepNum N u k L m L' m' ∧ M = stepMap N u k := by
  obtain ⟨N, hN, hM, hL', hm'⟩ := h
  have hc : ((L - 1 - m : ℕ) : ℝ) = (L : ℝ) - 1 - m := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  exact ⟨N, m * N + 1, (L - 1 - m) * N,
    ⟨hN, by push_cast; ring, by rw [Nat.cast_mul, hc], hmL, hL', hm'⟩, hM⟩

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem StepNum.N_pos : (0 : ℝ) < N := by
  have : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  linarith

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

/-- The step map from stage `n + 1` to stage `n`. -/
def stepOf (n : ℕ) : ℝ × ℝ → ℝ × ℝ := Classical.choose (stages_next S₀ n)

theorem phi_succ (n : ℕ) : (stages S₀ (n + 1)).φ = (stages S₀ n).φ ∘ stepOf S₀ n :=
  (Classical.choose_spec (stages_next S₀ n)).choose_spec.1

theorem stepData_stepOf (n : ℕ) : ∃ η, StepData (stages S₀ n).L (stages S₀ n).m
    (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m (stepOf S₀ n) η :=
  ⟨_, (Classical.choose_spec (stages_next S₀ n)).choose_spec.2.1⟩

theorem isStep_stepOf (n : ℕ) : IsStep (stages S₀ n).L (stages S₀ n).m
    (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m (stepOf S₀ n) :=
  (Classical.choose_spec (stages_next S₀ n)).choose_spec.2.2.1

/-- Stage `s + d`, in the coordinates of stage `s`. -/
def approx : ℕ → ℕ → Set (ℝ × ℝ)
  | s, 0 => rect (stages S₀ s).L
  | s, d + 1 => stepOf S₀ s '' approx (s + 1) d

/-- `I`, in the coordinates of stage `s`. -/
def Islice (s : ℕ) : Set (ℝ × ℝ) := ⋂ d, approx S₀ s d

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

/-- Links `i … j` of the standard strip form `[i, j + 1] × [0, 1]`. -/
theorem iUnion_slink {i j : ℕ} (hij : i ≤ j) :
    ⋃ l ∈ Icc i j, slink l = Icc (i : ℝ) (j + 1) ×ˢ Icc 0 1 := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun l hl => ?_
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
    have hi : (i : ℝ) ≤ l := by exact_mod_cast hl.1
    have hj : (l : ℝ) ≤ j := by exact_mod_cast hl.2
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) h1
    rcases le_or_gt ⌊x⌋₊ j with hf | hf
    · refine mem_iUnion₂.2 ⟨⌊x⌋₊, ⟨Nat.le_floor h1, hf⟩, ⟨Nat.floor_le hx0, ?_⟩, hy⟩
      exact (Nat.lt_floor_add_one x).le
    · refine mem_iUnion₂.2 ⟨j, ⟨hij, le_rfl⟩, ⟨?_, h2⟩, hy⟩
      have : ((j + 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.2 hf).trans (Nat.floor_le hx0)
      push_cast at this
      linarith

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

/-- The middle link of `Γₖ` contains one of `a`, `b`, `c`. -/
theorem mid_bad (k : ℕ) :
    Q.a ∈ (Q.Γ k).link (stage k).m ∨ Q.b ∈ (Q.Γ k).link (stage k).m ∨
      Q.c ∈ (Q.Γ k).link (stage k).m := by
  have hmem : pt (base planeHomeomorph) (1 + (k : Fin 3)) ∈ (Q.Γ k).link (stage k).m := by
    have := interior_subset (pt_mem (base planeHomeomorph) (1 + (k : Fin 3)) k)
    rwa [add_sub_cancel_right] at this
  rcases pt_cases (base planeHomeomorph) (1 + (k : Fin 3)) with h | h | h
  · rw [h] at hmem; exact Or.inl hmem
  · rw [h] at hmem; exact Or.inr (Or.inl hmem)
  · rw [h] at hmem; exact Or.inr (Or.inr hmem)

theorem Section.links_eq (U : Section Q) :
    U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ Icc 0 1) := by
  rw [← iUnion_slink U.i_le_j, image_iUnion₂]
  rfl

/-- The heights of a section: `I` over its links is `[i, j + 1] × heights U`, in the coordinates
of the stage of `Γₖ`. -/
def heights (U : Section Q) : Set ℝ :=
  {y | ((U.i : ℝ), y) ∈ Islice (base planeHomeomorph) (U.k + 1)}

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin


