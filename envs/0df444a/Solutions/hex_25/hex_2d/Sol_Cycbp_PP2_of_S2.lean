-- Prove2me | solution 1 for Cycbp.PP2_of_S2
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:01:54.389967+00:00
-- url     : https://prove2.me/submissions/641b981f-70fd-4998-b3a7-e37015f32591

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
import Theorems.hex_71.hex_27.Thm_Cycbp_PP_rev
import Theorems.hex_9b.hex_65.Thm_Cycbp_path_up
import Theorems.hex_a4.hex_15.Thm_Cycbp_path_S0_I
import Theorems.hex_c5.hex_d3.Thm_Cycbp_path_S0_II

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

end Cycbp

namespace Cycbp

open SimpleGraph

theorem PP2_of_kpath {k n : ℕ} {x y : Fin n} (hxy : x ≠ y) (h : HasKPath (PP k n 1) k x y) :
    (PP k n 2).Adj x y := by
  rw [PP, proc_succ]
  exact Or.inr ⟨hxy, h⟩

/-- Reflection for edges: `xy ∈ P_n^i` iff `(n−1−y)(n−1−x) ∈ P_n^i`. -/
theorem PP_adj_of_rev {k n i : ℕ} {x y : Fin n} (h : (PP k n i).Adj (Fin.rev y) (Fin.rev x)) :
    (PP k n i).Adj x y := ((PP_rev k n i y x).mp h).symm

end Cycbp

open Cycbp
open SimpleGraph

/-- **Lemma "round 2" (b)+(c), the direction used.** For `n ≥ 2b`, every pair whose difference lies
in `S_2` is an edge of `P_n^2`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by
  obtain ⟨s, p, q, hpq, he, he1⟩ := h
  have hy := y.isLt
  have hne : x ≠ y := fun e => by rw [e] at hxy; omega
  have hrx : (Fin.rev x).val = n - 1 - x.val := by simp [Fin.val_rev]; omega
  have hry : (Fin.rev y).val = n - 1 - y.val := by simp [Fin.val_rev]; omega
  have hner : Fin.rev y ≠ Fin.rev x := fun e => hne (Fin.rev_inj.mp e).symm
  rcases (by omega : 2 ≤ s ∨ s = 1 ∨ s = 0) with hs | rfl | rfl
  · -- (S_{≥2}): no room needed
    have h2 : 2 * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ hs
    exact PP2_of_kpath hne (path_up hk5 (s := s) (p := p) (q := q) (by omega) hpq (by omega)
      (by omega))
  · -- (S_1): room on the right, or (by reflection) on the left
    rw [one_mul] at he
    by_cases hr : x.val + p + (k - 1) < n
    · exact PP2_of_kpath hne (path_up hk5 (s := 1) (p := p) (q := q) le_rfl hpq (by omega) hr)
    · apply PP_adj_of_rev
      exact PP2_of_kpath hner (path_up hk5 (s := 1) (p := p) (q := q) le_rfl hpq
        (by rw [hrx, hry]; omega) (by rw [hry]; omega))
  · rw [zero_mul] at he
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · -- e = b: already an edge of P_n^1
      apply proc_mono k _ (by omega : 1 ≤ 2)
      exact (PP1_adj (by omega)).mpr (by omega)
    -- (S_0): e = p − q is even and ≥ 2
    have hpq2 : q + 1 < p := by omega
    -- the four cases (I), (II), (I'), (II'); by reflection assume x ≤ n − 1 − y
    have core : ∀ x' y' : Fin n, x'.val < y'.val → y'.val + q = x'.val + p →
        x'.val ≤ n - 1 - y'.val → (PP k n 2).Adj x' y' := by
      intro x' y' hxy' he' hlm
      have hne' : x' ≠ y' := fun e => by rw [e] at hxy'; omega
      have hy' := y'.isLt
      by_cases hl : q ≤ x'.val + 1
      · exact PP2_of_kpath hne' (path_S0_I hk5 hq (by omega) he' hpq2 hl (by omega))
      · exact PP2_of_kpath hne' (path_S0_II hk5 hq (by omega) he' hpq2 (by omega) (by omega))
    by_cases hlm : x.val ≤ n - 1 - y.val
    · exact core x y hxy (by omega) hlm
    · apply PP_adj_of_rev
      exact core (Fin.rev y) (Fin.rev x) (by rw [hrx, hry]; omega) (by rw [hrx, hry]; omega)
        (by rw [hrx, hry]; omega)
