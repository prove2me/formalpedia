-- Prove2me | solution 1 for FactorialHypergraph.card_small_largest_prime_factor_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:26.379849+00:00
-- url     : https://prove2.me/submissions/d063b391-7827-48e8-b3a0-f03cc0b45243

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_de.hex_b3.Thm_FactorialHypergraph_card_le_two_of_dvd_fq_lt

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (N y : ℕ) :
    ((Finset.Icc 1 N).filter
        (fun i => ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q ∧ q ≤ y)).card
      ≤ 2 * ((Finset.range (y + 1)).filter Nat.Prime).card := by
  classical
  set s : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun i => ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q ∧ q ≤ y) with hs
  set g : ℕ → ℕ := fun i =>
    if h : ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q ∧ q ≤ y then h.choose else 0 with hg
  have hgspec : ∀ i ∈ s, (g i).Prime ∧ g i ∣ fq i ∧ i < g i ∧ g i ≤ y := by
    intro i hi
    have h : ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q ∧ q ≤ y := by
      simp only [hs, Finset.mem_filter] at hi
      exact hi.2
    simp only [hg, dif_pos h]
    exact h.choose_spec
  have hfiber : ∀ b ∈ Finset.image g s, {i ∈ s | g i = b}.card ≤ 2 := by
    intro b hb
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hb
    refine card_le_two_of_dvd_fq_lt (hgspec i₀ hi₀).1 _ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have h := (hgspec i hi.1).2.2.1
      rw [hi.2] at h
      exact h
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have h := (hgspec i hi.1).2.1
      rw [hi.2] at h
      exact h
  have hmain := Finset.card_le_mul_card_image s 2 hfiber
  have himage : (Finset.image g s).card ≤ ((Finset.range (y + 1)).filter Nat.Prime).card := by
    refine Finset.card_le_card ?_
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have h := hgspec i hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.1⟩
  calc s.card ≤ 2 * (Finset.image g s).card := hmain
    _ ≤ 2 * ((Finset.range (y + 1)).filter Nat.Prime).card := Nat.mul_le_mul_left _ himage
end FactorialHypergraph
