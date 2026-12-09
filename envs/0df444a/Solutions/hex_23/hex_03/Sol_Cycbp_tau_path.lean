-- Prove2me | solution 1 for Cycbp.tau_path
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:05:26.206707+00:00
-- url     : https://prove2.me/submissions/2f892696-73f4-469d-a1fd-8ac3d93d147a

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
import Theorems.hex_bd.hex_69.Thm_Cycbp_PP_top_iff

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- r(n,k) is the least `ρ` with `n + F ≤ (k−1)^ρ`. -/
theorem r_eq_clog (n k : ℕ) : r n k = Nat.clog (k - 1) (n + F k) := rfl

theorem r_le_iff {n k ρ : ℕ} (hk : 3 ≤ k) : r n k ≤ ρ ↔ n + F k ≤ (k - 1) ^ ρ := by
  rw [r_eq_clog]
  exact Nat.clog_le_iff_le_pow (by omega)

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

/-- τ_k(G) ≤ t as soon as `G_t` is complete. -/
theorem runTime_le_of_top {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = ⊤) : runTime k G ≤ t :=
  runTime_le <| le_antisymm (proc_mono k G (Nat.le_succ t)) (h ▸ le_top)

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

end Cycbp

namespace Cycbp

open SimpleGraph

/-- `b² = F + 2b + 1`, i.e. `b² − F = 2k − 1`. -/
theorem sq_eq_F {k : ℕ} (hk5 : 5 ≤ k) : (k - 1) ^ 2 = F k + 2 * (k - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 1) ^ 2 = j * j + 8 * j + 16 := by
    rw [show j + 5 - 1 = j + 4 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

end Cycbp

open Cycbp
open SimpleGraph

/-- **Corollary (b).** For odd `k ≥ 5` and `n ≥ 2k − 2`: `τ_k(P_n) = r(n,k) = ⌈log_{k−1}(n + F)⌉`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    runTime k (pathGraph n) = r n k := by
  set ρ := r n k with hρ
  have hle : n + F k ≤ (k - 1) ^ ρ := (r_le_iff (by omega)).mp le_rfl
  have hsq := sq_eq_F hk5
  -- ρ ≥ 2, since n + F > b
  have hρ2 : 2 ≤ ρ := by
    by_contra h
    have h1 : ρ ≤ 1 := by omega
    have := (r_le_iff (n := n) (by omega)).mp h1
    rw [pow_one] at this
    omega
  have hgt : ¬ n + F k ≤ (k - 1) ^ (ρ - 1) := fun h =>
    absurd ((r_le_iff (by omega)).mpr h) (by omega)
  apply le_antisymm
  · exact runTime_le_of_top ((PP_top_iff hk5 hodd hn hρ2).mpr hle)
  · -- P_n^{ρ−1} is not complete, while P_n^ρ is
    have hne : PP k n (ρ - 1) ≠ ⊤ := by
      rcases (by omega : ρ - 1 = 1 ∨ 2 ≤ ρ - 1) with h | h
      · -- round 1 lacks the difference 2
        rw [h]
        intro htop
        have h2 : (PP k n 1).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
          rw [htop]; simp
        rw [PP1_adj (by omega)] at h2
        simp only at h2
        omega
      · exact fun htop => hgt ((PP_top_iff hk5 hodd hn h).mp htop)
    have := lt_runTime (k := k) (G := pathGraph n) (t := ρ - 1) (by
      rw [show ρ - 1 + 1 = ρ by omega]
      intro e
      exact hne (by rw [PP, e]; exact (PP_top_iff hk5 hodd hn hρ2).mpr hle))
    omega
