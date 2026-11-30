-- Prove2me | Definitions.hex_b1.hex_1f.Def_CB_74
-- name    : CB_74
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:02.485944+00:00
-- url     : https://prove2.me/theorems/b11ff58e-d0ee-5d90-8617-c1999f0af9ac
-- title:
--   Coordinating Boundaries library, part 74
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Chain` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_73`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5c.hex_33.Def_CB_73

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
theorem perm_flatMap_filter {α : Type} (l : List α) (key : α → ℕ) :
    ∀ N, ((List.range N).flatMap (fun μ => l.filter (fun a => decide (key a = μ)))).Perm
      (l.filter (fun a => decide (key a < N)))
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ((perm_flatMap_filter l key N).append_right _).trans ?_
    have h := List.filter_append_perm (fun a => decide (key a < N)) (l.filter (fun a => decide (key a < N + 1)))
    refine List.Perm.trans ?_ h
    rw [List.filter_filter, List.filter_filter]
    have e1 : (l.filter fun a => decide (key a < N) && decide (key a < N + 1)) =
        l.filter fun a => decide (key a < N) := by
      apply List.filter_congr; intro a _; by_cases h : key a < N <;> simp [h] <;> omega
    have e2 : (l.filter fun a => (!decide (key a < N)) && decide (key a < N + 1)) =
        l.filter fun a => decide (key a = N) := by
      apply List.filter_congr; intro a _; by_cases h : key a < N <;> simp [h] <;> omega
    rw [e1, e2]
theorem opt_chain (I : Instance) (hI : I.Valid) (hpos : 0 < OPT I) :
    ∃ ch : List (ℕ × ℕ × ℝ), ch.length = OPT I ∧ (ch.map (·.1)).Nodup ∧
      (∀ a ∈ ch, a.1 < (ofInst I).2.length ∧ a.2.1 < (ofInst I).1 ∧
        ((job (ofInst I) a.1).2.1 : ℝ) ≤ a.2.2 ∧
        a.2.2 + ((job (ofInst I) a.1).1 : ℝ) ≤ ((job (ofInst I) a.1).2.2 : ℝ)) ∧
      ch.Pairwise (fun a b : ℕ × ℕ × ℝ => a.2.1 ≤ b.2.1 ∧
        (a.2.1 = b.2.1 → a.2.2 + ((job (ofInst I) a.1).1 : ℝ) ≤ b.2.2)) := by
  obtain ⟨l, hok, hnd, hlt, hlen⟩ := opt_seq I hI hpos
  set ch := (List.range I.n).flatMap (fun μ => l.filter (fun a => decide (a.2.1 = μ))) with hch
  have hperm : ch.Perm l := by
    have := perm_flatMap_filter l (fun a => a.2.1) I.n
    rw [List.filter_eq_self.2 (fun a ha => by simp [(hlt a ha).2.2])] at this
    exact this
  refine ⟨ch, by rw [hperm.length_eq, hlen], (hperm.map _).nodup_iff.2 hnd, ?_, ?_⟩
  · intro a ha
    have ha' := hperm.subset ha
    obtain ⟨h1, h2, -⟩ := hlt a ha'
    obtain ⟨r1, r2, -⟩ := hok.1 a ha'
    exact ⟨by rw [ofInst_len]; exact h1, h2, r1, r2⟩
  · rw [hch, List.pairwise_flatMap]
    refine ⟨fun μ _ => ?_, ?_⟩
    · have hpw := hok.2.filter (fun a => decide (a.2.1 = μ))
      refine hpw.imp_of_mem (fun {a b} ha hb hab => ?_)
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      refine ⟨by omega, fun h => hab h⟩
    · refine List.pairwise_lt_range.imp (fun {μ1 μ2} h12 => ?_)
      intro x hx y hy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      refine ⟨by omega, fun h => by omega⟩
end CoordBoundaries.Throughput.CC
end


