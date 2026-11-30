-- Prove2me | solution 1 for N4Code.W3primeSum_le_W3primeSumWide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:44.451382+00:00
-- url     : https://prove2.me/submissions/2e97bb49-7af2-4a48-bdfb-320c200bf3ca

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h36 : count C 3 ≤ count C 6) :
    W3primeSum C d ≤ W3primeSumWide C d := by
  have hsub_even : Even (count C 6 - count C 3) := (Nat.even_sub h36).2 hpar36.symm
  rcases hsub_even with ⟨rr, hrr⟩
  have hrr2 : count C 6 - count C 3 = 2 * rr := by omega
  have hdiv : (count C 6 - count C 3) / 2 = rr := by
    rw [hrr2, Nat.mul_div_right rr (by decide : 0 < 2)]
  have havg : (count C 3 + count C 6) / 2 = count C 3 + rr := by
    have hpar_sum : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
    rcases hpar_sum with ⟨kk, hkk⟩
    have hkk2 : count C 3 + count C 6 = 2 * kk := by omega
    have hrel : kk = count C 3 + rr := by omega
    rw [hkk2, Nat.mul_div_right kk (by decide : 0 < 2), hrel]
  let S := Finset.Icc 0 ((count C 3 + count C 6) / 2)
  let B' : ℕ → ℕ → ℕ := fun w3 w6 =>
    if W3primeMem C d w3 w6 then
      Nat.choose (count C 3) (w6 - rr) * Nat.choose (count C 5) (w5Arg C w6) *
        Nat.choose (count C 6) (rr + w3)
    else 0
  have h6sub : S ⊆ Finset.Icc 0 (count C 6) := by
    intro x hx
    have hxle : x ≤ (count C 3 + count C 6) / 2 := (Finset.mem_Icc.mp hx).2
    have hxle' : x ≤ count C 3 + rr := by
      rw [havg] at hxle
      exact hxle
    have h6eq : count C 6 = count C 3 + 2 * rr := by omega
    clear hdiv havg hxle hx hrr hrr2 h36
    have hmid : count C 3 + rr ≤ count C 6 := by
      rw [h6eq]
      omega
    simpa [Finset.mem_Icc] using le_trans hxle' hmid
  have h3sub : Finset.Icc 0 (count C 3) ⊆ S := by
    intro x hx
    have hxle : x ≤ count C 3 := (Finset.mem_Icc.mp hx).2
    have h : x ≤ count C 3 + rr := by omega
    simpa [S, Finset.mem_Icc, havg] using h
  have hshrink : W3primeSum C d = ∑ w3 ∈ Finset.Icc 0 (count C 3), ∑ w6 ∈ S, B' w3 w6 := by
    unfold W3primeSum
    apply Finset.sum_congr rfl; intro w3 hw3
    rw [hdiv]
    exact (Finset.sum_subset h6sub (by
      intro w6 hw6Icc hw6not
      have hw6gt : (count C 3 + count C 6) / 2 < w6 := by
        have hle : w6 ≤ count C 6 := (Finset.mem_Icc.mp hw6Icc).2
        have hnot : w6 ∉ S := hw6not
        have hnotle : ¬ w6 ≤ (count C 3 + count C 6) / 2 := by
          intro h
          exact hnot (by dsimp [S]; simp [Finset.mem_Icc, h])
        omega
      have hlt : count C 3 < w6 - rr := by
        rw [havg] at hw6gt
        omega
      have hchoose : Nat.choose (count C 3) (w6 - rr) = 0 := Nat.choose_eq_zero_of_lt hlt
      by_cases hW : W3primeMem C d w3 w6
      · rw [if_pos hW, hchoose]
        simp
      · rw [if_neg hW])).symm
  have hext : (∑ w3 ∈ Finset.Icc 0 (count C 3), ∑ w6 ∈ S, B' w3 w6) ≤
      ∑ w3 ∈ S, ∑ w6 ∈ S, B' w3 w6 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg h3sub ?_
    intro w3 hw3S hw3not
    exact Finset.sum_nonneg (by intro w6 hw6; dsimp [B']; exact Nat.zero_le _)
  have hwide : W3primeSumWide C d = ∑ w3 ∈ S, ∑ w6 ∈ S, B' w3 w6 := by
    unfold W3primeSumWide
    dsimp [S, B']
    rw [hdiv]
  calc
    W3primeSum C d = ∑ w3 ∈ Finset.Icc 0 (count C 3), ∑ w6 ∈ S, B' w3 w6 := hshrink
    _ ≤ ∑ w3 ∈ S, ∑ w6 ∈ S, B' w3 w6 := hext
    _ = W3primeSumWide C d := hwide.symm
end N4Code
