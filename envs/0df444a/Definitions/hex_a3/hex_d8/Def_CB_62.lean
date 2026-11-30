-- Prove2me | Definitions.hex_a3.hex_d8.Def_CB_62
-- name    : CB_62
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:38:17.596515+00:00
-- url     : https://prove2.me/theorems/a3d8bcee-f93e-589b-979f-0a74cc2699a5
-- title:
--   Coordinating Boundaries library, part 62
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.Top.MainOfG` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_61`, `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_fa.hex_91.Def_CB_61
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical Turing Turing.MultiTapeTM CongruencyTU
namespace CoordBoundaries.Throughput.Wrap
noncomputable def rho (mode : Bool) (ε : ℝ) : ℝ := if mode then 21 / 17 + ε else 17 / 13 + ε
noncomputable def avgG (G : List ℤ × List Bool → List ℤ) (mode : Bool) (k c : ℕ) (I : Instance) : ℝ :=
  (∑ d : Fin (bitSize (padIn mode k c I)) → Bool,
      (thr I (G (padIn mode k c I, List.ofFn d)) : ℝ)) / 2 ^ (bitSize (padIn mode k c I))
def GSpec (G : List ℤ × List Bool → List ℤ) : Prop :=
  ∀ (mode : Bool) (ε : ℝ), 0 < ε → ∃ k c : ℕ, ∀ I : Instance, I.Valid →
    (∀ d : Fin (bitSize (padIn mode k c I)) → Bool, OutFeasible I (G (padIn mode k c I, List.ofFn d))) ∧
    (OPT I : ℝ) ≤ rho mode ε * avgG G mode k c I
theorem avg_congr {R1 R2 : ℕ} (h : R1 = R2) (f : List Bool → ℝ) :
    (∑ d : Fin R1 → Bool, f (List.ofFn d)) / 2 ^ R1 = (∑ d : Fin R2 → Bool, f (List.ofFn d)) / 2 ^ R2 := by
  subst h; rfl
theorem approx_of_G (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (hS : GSpec G)
    (hout : ∀ (y : List ℤ) (cs : List Bool), ∀ z ∈ G (y, cs), z.natAbs ≤ maxAbs y) :
    ∃ p : Polynomial ℕ, ∀ (mode : Bool) (ε : ℝ), 0 < ε → ∃ c : ℕ,
      ApproxWithin (rho mode ε) (fun _ => True) (fun I => (max 1 (vOf mode I)) ^ c * p.eval (N I)) := by
  obtain ⟨p0, hw⟩ := wrap G hG Polynomial.X hout
  refine ⟨p0, fun mode ε hε => ?_⟩
  obtain ⟨k, c, hkc⟩ := hS mode ε hε
  obtain ⟨P, q, c', hP⟩ := hw mode k c
  refine ⟨c', P, q, fun I hI _ => ?_⟩
  obtain ⟨hR, hrun⟩ := hP p0 (fun _ => le_rfl) I hI
  obtain ⟨hfeas, hopt⟩ := hkc I hI
  have hX : (Polynomial.X : Polynomial ℕ).eval (bitSize (padIn mode k c I)) = bitSize (padIn mode k c I) :=
    Polynomial.eval_X
  refine ⟨⟨fun cs => (hrun cs).1, fun cs => ?_⟩, ?_⟩
  · rw [(hrun cs).2]
    have := hfeas (fun i => extendCoins cs (Fin.cast hX.symm i))
    convert this using 3
    exact List.ofFn_congr hX _
  · unfold expThr
    show (OPT I : ℝ) ≤ rho mode ε * ((∑ cs : Fin ((max 1 (vOf mode I)) ^ c' * p0.eval (N I)) → Bool,
        (thr I (outputAfter P noOracle (extendCoins cs) (enc I)
          ((max 1 (vOf mode I)) ^ c' * p0.eval (N I))) : ℝ)) / 2 ^ ((max 1 (vOf mode I)) ^ c' * p0.eval (N I)))
    have hsum : (∑ cs : Fin ((max 1 (vOf mode I)) ^ c' * p0.eval (N I)) → Bool,
        (thr I (outputAfter P noOracle (extendCoins cs) (enc I)
          ((max 1 (vOf mode I)) ^ c' * p0.eval (N I))) : ℝ)) =
        ∑ cs : Fin ((max 1 (vOf mode I)) ^ c' * p0.eval (N I)) → Bool,
          (fun l : List Bool => (thr I (G (padIn mode k c I, l)) : ℝ))
            (List.ofFn (fun i : Fin ((Polynomial.X : Polynomial ℕ).eval (bitSize (padIn mode k c I))) =>
              extendCoins cs i)) := by
      refine Finset.sum_congr rfl fun cs _ => ?_
      rw [(hrun cs).2]
    have h2 := avg_prefix _ _ hR (fun l : List Bool => (thr I (G (padIn mode k c I, l)) : ℝ))
    rw [hsum]; beta_reduce; beta_reduce at h2
    rw [h2, avg_congr hX (fun l : List Bool => (thr I (G (padIn mode k c I, l)) : ℝ))]
    exact hopt
end CoordBoundaries.Throughput.Wrap
end


