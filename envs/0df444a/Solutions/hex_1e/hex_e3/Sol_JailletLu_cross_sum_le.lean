-- Prove2me | solution 1 for JailletLu.cross_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:34:47.788147+00:00
-- url     : https://prove2.me/submissions/898a6950-ff6e-409a-9dff-b53d0da59a64

import Mathlib
import Definitions.hex_5c.hex_64.Def_JailletLu_LP4Feasible
import Definitions.hex_5e.hex_dc.Def_JailletLu_IsAdmissibleOrder
import Definitions.hex_f8.hex_f4.Def_JailletLu_fTot
import Definitions.hex_fe.hex_ab.Def_JailletLu_fStar
import Definitions.hex_71.hex_5e.Def_JailletLu_m
import Definitions.hex_99.hex_f3.Def_JailletLu_Astar
import Definitions.hex_f1.hex_0f.Def_JailletLu_beta
import Definitions.hex_45.hex_f2.Def_JailletLu_sA
import Definitions.hex_8a.hex_83.Def_JailletLu_g
import Theorems.hex_a8.hex_90.Thm_JailletLu_claim3
import Theorems.hex_97.hex_20.Thm_JailletLu_ineq5
import Theorems.hex_b7.hex_c0.Thm_JailletLu_m_symm

open JailletLu MeasureTheory Set


private theorem jl_mi_nonneg {A I : Type*} [Fintype A] [DecidableEq A]
    (r : I → ℝ) (f : A → I → ℝ) (ord : I → List (Option A))
    (i : I) (b c : Option A) : 0 ≤ mi r f ord i b c := by
  exact ENNReal.toReal_nonneg

private theorem jl_mi_le_f {A I : Type*} [Fintype A] [DecidableEq A]
    (r : I → ℝ) (f : A → I → ℝ) (ord : I → List (Option A))
    (a : A) (b : Option A) (i : I) (hf : 0 ≤ f a i) :
    mi r f ord i (some a) b ≤ f a i := by
  unfold mi
  have hsub : {x : ℝ | x ∈ Icc 0 (r i) ∧ x ∈ J r f ord i (some a) ∧
      rot (r i) x ∈ J r f ord i b} ⊆ J r f ord i (some a) := fun x hx => hx.2.1
  have hm := measure_mono (μ := volume) hsub
  by_cases ha : some a ∈ ord i
  · have hj : volume (J r f ord i (some a)) = ENNReal.ofReal (f a i) := by
      rw [J, if_pos ha, Real.volume_Icc]
      simp [fA]
    rw [hj] at hm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hf)
  · rw [show volume (J r f ord i (some a)) = 0 by simp [J, ha]] at hm
    rw [le_antisymm hm bot_le, ENNReal.toReal_zero]
    exact hf


theorem solution {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (E : Set (A × I)) (r : I → ℝ) (hr : ∀ i, r i ≤ 1) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) (a : A) :
    ∑ b ∈ Astar a, g (fStar f b) (m r f ord b (some a)) ≤
      Real.exp (-1) * (sA r f ord a - beta r f ord a) + g 1 (beta r f ord a) := by
  have hm0 (b c : Option A) : 0 ≤ m r f ord b c := by
    unfold m
    exact Finset.sum_nonneg fun i _ => jl_mi_nonneg r f ord i b c
  have hrow (u : A) (b : Option A) : m r f ord (some u) b ≤ fTot f u := by
    unfold m fTot
    exact Finset.sum_le_sum fun i _ => jl_mi_le_f r f ord u b i (hf.1 u i)
  have hsym := (m_symm E r hr n f hf ord hord).2
  have hstar1 (b : Option A) : fStar f b ≤ 1 := by
    cases b with
    | none => simp [fStar]
    | some u => exact hf.2.2.1 u
  have hmf (b : Option A) : m r f ord b (some a) ≤ fStar f b := by
    cases b with
    | none =>
      rw [hsym none (some a), fStar]
      exact (hrow a none).trans (hf.2.2.1 a)
    | some u => exact hrow u (some a)
  let S := Astar a
  let M := fun j : Option A => m r f ord (some a) j
  let F := fun j : Option A => g (fStar f j) (m r f ord j (some a))
  have hn : S.Nonempty := ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup' hn M
  have hbe : beta r f ord a = M b := he
  have hb0 : 0 ≤ beta r f ord a := by rw [hbe]; exact hm0 (some a) b
  have hterm (j : Option A) : F j ≤ Real.exp (-1) * M j := by
    have h := ineq5 (fStar f j) (m r f ord j (some a))
      ((hm0 j (some a)).trans (hmf j)) (hstar1 j) (hm0 j (some a)) (hmf j)
    have ht := h.1.trans h.2
    change g (fStar f j) (m r f ord j (some a)) ≤ Real.exp (-1)*m r f ord (some a) j
    unfold g
    rw [← hsym j (some a)]
    exact ht
  have hb_eq : m r f ord b (some a) = beta r f ord a := by
    rw [hsym b (some a), hbe] <;> rfl
  have hspecial : F b ≤ g 1 (beta r f ord a) := by
    change g (fStar f b) (m r f ord b (some a)) ≤ _
    rw [hb_eq]
    have hbf : beta r f ord a ≤ fStar f b := by rw [← hb_eq]; exact hmf b
    exact (claim3.2.1 _ hb0) (show fStar f b ∈ Ici (beta r f ord a) from hbf)
      (show (1:ℝ) ∈ Ici (beta r f ord a) from hbf.trans (hstar1 b)) (hstar1 b)
  have hsum : (∑ j ∈ S.erase b, F j) ≤ Real.exp (-1) * ∑ j ∈ S.erase b, M j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  have hs : (∑ j ∈ S.erase b, M j) = sA r f ord a - beta r f ord a := by
    have hh := Finset.sum_erase_add S M hb
    change (∑ j ∈ S.erase b, M j) + M b = sA r f ord a at hh
    rw [← hbe] at hh
    linarith
  change (∑ j ∈ S, F j) ≤ _
  calc
    _ = (∑ j ∈ S.erase b, F j) + F b := (Finset.sum_erase_add S F hb).symm
    _ ≤ Real.exp (-1) * (∑ j ∈ S.erase b, M j) + g 1 (beta r f ord a) := add_le_add hsum hspecial
    _ = _ := by rw [hs]
