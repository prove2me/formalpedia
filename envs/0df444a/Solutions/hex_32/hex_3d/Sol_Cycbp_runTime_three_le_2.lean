-- Prove2me | solution 2 for Cycbp.runTime_three_le
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:36:32.901344+00:00
-- url     : https://prove2.me/submissions/b952bb56-bcb2-4233-ab99-a53031a3cb81

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_d0.hex_09.Thm_Cycbp_k3_adj_of_walk

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

/-- A walk of `H` whose edges join `G`-reachable vertices joins `G`-reachable vertices. -/
theorem reach_of_walk {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {a b : V}
    (w : H.Walk a b) : G.Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih => exact (hH _ _ h).trans ih

/-- **(Comp), part 1.** The process never joins two components. -/
theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by
  intro i
  induction i with
  | zero => intro a b h; exact (show G.Adj a b from h).reachable
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h
    rcases h with h | ⟨-, w, -, -⟩
    · exact ih a b h
    · exact reach_of_walk ih w

end Cycbp

open Cycbp
open SimpleGraph

/-- For every graph `G` on `Fin n`, `τ_{K_3}(G) ≤ ⌈log₂(n − 1)⌉` (as `Nat.clog 2 (n - 1)`). -/
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) :
    runTime 3 G ≤ Nat.clog 2 (n - 1) := by
  set t := Nat.clog 2 (n - 1) with ht
  apply runTime_le
  have hclique : ∀ x y : Fin n, G.Reachable x y → x ≠ y → (proc 3 G t).Adj x y := by
    intro x y hr hne
    obtain ⟨p⟩ := hr
    classical
    have hlt := (p.bypass_isPath).length_lt
    simp only [Fintype.card_fin] at hlt
    have h2 : n - 1 ≤ 2 ^ t := Nat.le_pow_clog (b := 2) (by norm_num) (n - 1)
    rcases k3_adj_of_walk G t p.bypass (by omega) with h | h
    · exact absurd h hne
    · exact h
  apply le_antisymm (proc_mono 3 G (Nat.le_succ t))
  rw [proc_succ]
  intro x y h
  rcases h with h | ⟨hne, p, _, hl⟩
  · exact h
  · apply hclique x y _ hne
    exact reach_of_walk (reach_proc (k := 3) G t) p
