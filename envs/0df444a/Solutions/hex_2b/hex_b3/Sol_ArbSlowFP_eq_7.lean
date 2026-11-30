-- Prove2me | solution 1 for ArbSlowFP.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T17:57:30.954341+00:00
-- url     : https://prove2.me/submissions/0a546eb9-ada6-44af-8eff-03e7553e0795

import Mathlib
import Definitions.hex_73.hex_57.Def_ArbSlowFP_ValidFrom

open Matrix

open ArbSlowFP

namespace P2MHole01_b36c55a0
universe u_1
theorem solution {ι : Type u_1} (A : Matrix ι ι ℚ) (f : ι → ℚ) (i : ℕ → ι) (t : ℕ) :
  procScore A f i (t + (1 : ℕ)) = play A (procScore A f i t) (i t) := by
  unfold procScore scoreAfter
  rw [List.range_succ]
  simp [List.map_append, List.foldl_append]
end P2MHole01_b36c55a0

/- One step of the process (6) is one play of `i t` from the score state `u_t`:
   `procScore (t+1) = play A (procScore t) (i t)`.
   From `List.range (t+1) = range t ++ [t]`, `map` distributes over `++`, and a
   `foldl` (a `scoreAfter`) over `w ++ [a]` is one `play` after the fold of `w`. -/
-- riskiest
theorem procScore_succ {ι : Type*} (A : Matrix ι ι ℚ) (f : ι → ℚ) (i : ℕ → ι) (t : ℕ) :
    procScore A f i (t + 1) = play A (procScore A f i t) (i t) := by
  (first | exact P2MHole01_b36c55a0.solution A f i t | (apply P2MHole01_b36c55a0.solution <;> assumption))

namespace P2MHole02_e188851e
universe u_1
theorem solution {ι : Type u_1} (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (a : ι) : A a a = (0 : ℚ) := by
  have h2 : (-A)ᵀ = A := by
    rw [← hA]
    exact Matrix.transpose_transpose A
  have h1 : A a a = -(A a a) := by
    calc
      A a a = ((-A)ᵀ) a a := by rw [h2]
      _ = (-A) a a := by rw [Matrix.transpose_apply]
      _ = -(A a a) := by rw [Matrix.neg_apply]
  linarith
end P2MHole02_e188851e

/- Skew-symmetry `Aᵀ = -A` forces the diagonal to vanish: `A a a = 0`
   (`A a a = -(A a a)` by `Matrix.transp_apply`, hence zero). -/
theorem diag_zero {ι : Type*} (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (a : ι) : A a a = 0 := by
  (first | exact P2MHole02_e188851e.solution A hA a | (apply P2MHole02_e188851e.solution <;> assumption))

namespace P2MHole03_c365c336
universe u_1
theorem solution {ι : Type u_1} [inst : Fintype ι] [inst_1 : Nonempty ι] (u : ι → ℚ) (a : ι)
  (hmax : ∀ (j : ι), u j ≤ u a) : height u = u a := by
  have h1 : height u ≤ u a := Finset.sup'_le Finset.univ_nonempty u (fun b _ => hmax b)
  have h2 : u a ≤ height u := Finset.le_sup' u (Finset.mem_univ a)
  exact le_antisymm h1 h2
end P2MHole03_c365c336

/- A maximizer attains the height: if `a` maximizes `u`, then `height u = u a`
   (`Finset.sup'_eq` on `Finset.univ`). -/
theorem height_eq_of_max {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℚ) (a : ι)
    (hmax : ∀ j, u j ≤ u a) : height u = u a := by
  (first | exact P2MHole03_c365c336.solution u a hmax | (apply P2MHole03_c365c336.solution <;> assumption))

namespace P2MHole04_3f005c5d
universe u_1
theorem solution {ι : Type u_1} [inst : Fintype ι] [inst_1 : Nonempty ι] (u : ι → ℚ) (a : ι) :
  u a ≤ height u := by
  dsimp [height]
  exact Finset.le_sup' u (Finset.mem_univ a)
end P2MHole04_3f005c5d

/- The height dominates every score: `u a ≤ height u`
   (`Finset.le_sup'` on `Finset.univ`, since `a ∈ Finset.univ`). -/
theorem height_ge_at {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℚ) (a : ι) :
    u a ≤ height u := by
  (first | exact P2MHole04_3f005c5d.solution u a | (apply P2MHole04_3f005c5d.solution <;> assumption))

/- Since `A a a = 0`, playing `a` leaves its own score unchanged: `play A u a a = u a`. -/
theorem play_own_score {ι : Type*} (A : Matrix ι ι ℚ) (u : ι → ℚ) (a : ι)
    (haa : A a a = 0) : play A u a a = u a := by
  rw [play, haa, add_zero]

/-- Eq. (7), p.13 (arXiv:2610.08768, version of November 3, 2026, sha256 977c34b6…): since `A_ii = 0`,
playing a maximizing action leaves its own score unchanged, so `H_{t+1} ≥ H_t` along the process (6). -/
theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℚ) (hA : Aᵀ = -A)
    (rank : ι → ℕ) (f : ι → ℚ) (i : ℕ → ι) (hi : IsPriorityRun A rank f i) (t : ℕ) :
    height (procScore A f i t) ≤ height (procScore A f i (t + 1)) := by
  set u := procScore A f i t with hu
  set a := i t with ha
  have hpm : IsPriorityMax rank u a := by simpa [hu, ha] using hi t
  have hown : play A u a a = u a := by rw [play_own_score A u a (diag_zero A hA a)]
  have hstep : procScore A f i (t + 1) = play A u a := by simpa [hu, ha] using procScore_succ A f i t
  calc height u
      _ = u a := height_eq_of_max u a hpm.1
      _ ≤ play A u a a := le_of_eq hown.symm
      _ ≤ height (procScore A f i (t + 1)) := by
        simpa [hstep] using height_ge_at (play A u a) a
