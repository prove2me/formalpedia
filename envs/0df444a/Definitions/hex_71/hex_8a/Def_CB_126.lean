-- Prove2me | Definitions.hex_71.hex_8a.Def_CB_126
-- name    : CB_126
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:50:53.933532+00:00
-- url     : https://prove2.me/theorems/718a4314-baad-58a8-86a9-76a79ddf8626
-- title:
--   Coordinating Boundaries library, part 126
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.MainC` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_125`, `Definitions.Def_CB_23`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_f5.hex_5c.Def_CB_125
import Definitions.hex_01.hex_3d.Def_CB_23

section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
theorem feasB_len (I : Instance) (l : LSched) (h : feasB (ofInst I) l = true) : l.length ≤ I.n := by
  unfold feasB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, _⟩ := h
  have hsub : (l.map Prod.fst).toFinset ⊆ Finset.range I.n := by
    intro j hj
    rw [List.mem_toFinset, List.mem_map] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have := hall t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, ofInst_len] at this
    exact Finset.mem_range.2 this.1.1.1
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
  exact this
theorem clean_len (I : Instance) (l : LSched) : (clean (ofInst I) l).length ≤ I.n := by
  unfold clean
  split_ifs with h
  · exact feasB_len I l h
  · simp
theorem fixW_pos (w : List ℕ) : 0 < (fixW w).sum := by
  unfold fixW; split_ifs with h
  · simp
  · omega
theorem a1F_correct : ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (cfg : CfgL)
      (xq : List (List (ℕ × ℕ))) (πq : PiL) (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ),
      PartOf pl P → Rep I P K cfg xq πq s π → s.FullConsistent π →
      ∃ (X : Finset (Fin I.n × Fin I.n)) (side : Fin I.n → Bool) (μ : Tuple I P → ℝ),
        s.IsMaximalCrossMatching X ∧ s.SideRule side ∧ IsLaw P K μ ∧ s.HasMarginals μ ∧
        Separates P μ (s.coordSet X ∅) ∧
        ∀ b R : ℕ, 2 * P.len * b ≤ R →
          (∑ w ∈ outcomes P K ×ˢ outcomes P K,
              s.prodProb w.1 * μ w.2 * (max (s.Ax w.1) (s.Akeep side (s.coordSet X ∅) w.2) : ℝ)) -
            2 * P.len * ((cfg.map List.length).sum + 1) * I.n / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (a1F ((pl, cfg, xq, πq), ofInst I, b, cs))).length : ℝ)) := by
  intro I hI P K pl cfg xq πq s π hP hR hπ
  have hμ := μF_props hI hP hR hπ
  refine ⟨XF (pl, cfg, xq, πq) I, fun j => sideB (pl, cfg, xq, πq) (ofInst I) j, μF (pl, cfg, xq, πq) I P s π,
    XF_max hP hR, side_ok hP hR hI, hμ.1, hμ.2.1, hμ.2.2, ?_⟩
  intro b R hbR
  set wt := wtR (prm (pl, cfg, xq, πq) (ofInst I))
  set h : List ℕ → ℝ := fun l => ((clean (ofInst I) (outG (pl, cfg, xq, πq) (ofInst I) l)).length : ℝ)
  have hmain := main_ineq hI hP hR hπ h (fun l => by positivity)
    (fun w => (max (s.Ax w.1) (s.Akeep (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j)
      (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) w.2) : ℝ))
    (fun w hw => out_ge hI hP hR w.1 w.2 (Finset.mem_product.1 hw).1 (Finset.mem_product.1 hw).2)
  have hclose := runSeq_close wt h (I.n : ℝ) ((cfg.map List.length).sum + 1) b (2 * P.len) R []
    (fun hist => ⟨by simp only [wt, wtR]; exact fixW_pos _, wtR_length hI hP hR hπ hist⟩)
    (fun l => by
      rw [abs_of_nonneg (by positivity)]
      simp only [h]; exact_mod_cast clean_len I _)
    (by rw [show 2 * P.len * b = 2 * P.len * b from rfl] at hbR; exact hbR)
  have ha1 : (fun cs => ((clean (ofInst I) (a1F ((pl, cfg, xq, πq), ofInst I, b, cs))).length : ℝ)) =
      fun cs => h (runSeq wt b (2 * P.len) [] cs) := by
    funext cs
    simp only [a1F, h, wt, hP.1]
  rw [ha1]
  have habs := (abs_le.1 hclose).1
  push_cast at habs ⊢
  linarith
end R3
end CoordBoundaries.Throughput
end


