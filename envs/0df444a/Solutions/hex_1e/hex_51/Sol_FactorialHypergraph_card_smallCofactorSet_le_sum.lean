-- Prove2me | solution 1 for FactorialHypergraph.card_smallCofactorSet_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:55:58.234617+00:00
-- url     : https://prove2.me/submissions/bf267b05-91df-416e-8de8-5d559d0cef97

import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Theorems.hex_58.hex_fe.Thm_FactorialHypergraph_dvd_fq_congr
import Theorems.hex_d1.hex_0c.Thm_FactorialHypergraph_mem_Tset
import Theorems.hex_d6.hex_97.Thm_FactorialHypergraph_mem_smallCofactorSet


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (α : ℝ) (L Y : ℕ)
    (hY : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (L : ℝ) ^ α → m ≤ Y) :
    (smallCofactorSet α L).card
      ≤ ∑ m ∈ Finset.Icc 1 Y, ∑ a ∈ (Finset.range m).filter (fun a => m ∣ fq a),
          ((Tset L m a).filter
            (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card := by
  classical
  have hsub : smallCofactorSet α L ⊆
      (Finset.Icc 1 Y).biUnion (fun m =>
        ((Finset.range m).filter (fun a => m ∣ fq a)).biUnion (fun a =>
          ((Tset L m a).filter
            (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).image
              (fun t => a + m * t))) := by
    intro i hi
    obtain ⟨⟨hi1, hiL⟩, m, q, hq, hfi, hmL, hLq⟩ := mem_smallCofactorSet.mp hi
    have hfqpos : 0 < fq i := by unfold fq; positivity
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hfi; simp at hfi; omega
      · exact h
    have hmY : m ≤ Y := hY m hm0 hmL
    set a := i % m with ha
    set t := i / m with ht
    have hia : i = a + m * t := (Nat.mod_add_div i m).symm
    have ham : a < m := Nat.mod_lt _ hm0
    have hdvd : m ∣ fq a := by
      have hcong : a ≡ i [MOD m] := Nat.mod_modEq i m
      exact (dvd_fq_congr hcong).mpr ⟨q, hfi⟩
    have hG : Gpoly m a t = q := by
      have hval : fq (a + m * t) = m * q := by rw [← hia]; exact hfi
      unfold Gpoly
      rw [hval, Nat.mul_div_cancel_left _ hm0]
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm0, hmY⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ham, hdvd⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨t, ?_, hia.symm⟩
    refine Finset.mem_filter.mpr ⟨(mem_Tset hm0).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hG]
    exact ⟨hq, hLq⟩
  calc (smallCofactorSet α L).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 Y, (((Finset.range m).filter (fun a => m ∣ fq a)).biUnion (fun a =>
          ((Tset L m a).filter
            (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).image
              (fun t => a + m * t))).card := Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 1 Y, ∑ a ∈ (Finset.range m).filter (fun a => m ∣ fq a),
          ((Tset L m a).filter
            (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun a _ => Finset.card_image_le))
end FactorialHypergraph
