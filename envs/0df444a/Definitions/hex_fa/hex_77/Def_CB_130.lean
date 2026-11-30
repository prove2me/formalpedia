-- Prove2me | Definitions.hex_fa.hex_77.Def_CB_130
-- name    : CB_130
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:09:54.549133+00:00
-- url     : https://prove2.me/theorems/fa7784ad-028e-5d79-8ec7-39a3d95e2ac6
-- title:
--   Coordinating Boundaries library, part 130
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SLP.Strong` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_21`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d5.hex_0d.Def_CB_21

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open LPS Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding
theorem lpF_strong (A : List (List ℤ)) (b c : List ℤ) (hrows : ∀ row ∈ A, row.length = c.length)
    (hb : b.length = A.length) (sol : List (ℕ × ℕ)) (h : lpF (A, b, c) = some sol) :
    (∀ e ∈ sol, 0 < e.2) ∧ Feas A b c.length (toQ sol) ∧
      ∀ x', Feas A b c.length x' →
        dot (c.map (fun z : ℤ => (z : ℚ))) x' ≤ dot (c.map (fun z : ℤ => (z : ℚ))) (toQ sol) := by
  obtain ⟨cert, hsol, hval⟩ := solveL_spec _ _ (toProg A b c)
  rw [encodeProgram_toProg A b c hrows hb] at hsol
  unfold lpF at h
  simp only at h
  rw [hsol] at h
  cases cert with
  | infeasible y => simp [LPS.dec, encodeCertificate] at h
  | unbounded x d => simp [LPS.dec, encodeCertificate] at h
  | optimal x y =>
    obtain ⟨hpx, hdy, heq⟩ := hval
    rw [dec_cert x y hpx.1] at h
    cases h
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact (x j).den_pos
    · rw [toQ_cert x hpx.1]
      have hl : (List.ofFn x).length = c.length := by simp
      have e : vec (List.ofFn x) hl = x := by funext j; simp [vec]
      rw [feas_iff A b c hrows _ hl, e]; exact hpx
    · intro x' hx'
      rw [toQ_cert x hpx.1]
      have hl : (List.ofFn x).length = c.length := by simp
      have e : vec (List.ofFn x) hl = x := by funext j; simp [vec]
      rw [obj_eq A b c x' hx'.1, obj_eq A b c _ hl, e, heq]
      exact weak_duality _ _ y ((feas_iff A b c hrows x' hx'.1).1 hx') hdy
end CoordBoundaries.Throughput.SLP
end


