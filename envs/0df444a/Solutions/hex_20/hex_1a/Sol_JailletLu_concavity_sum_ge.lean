-- Prove2me | solution 1 for JailletLu.concavity_sum_ge
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:29:54.931759+00:00
-- url     : https://prove2.me/submissions/a33d55df-09ed-440d-9a0c-a8d6f7b37004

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
    sA r f ord a / beta r f ord a * g (fTot f a) (beta r f ord a) ≤
      ∑ b ∈ Astar a, g (fTot f a) (m r f ord (some a) b) := by
  have hm0 (b : Option A) : 0 ≤ m r f ord (some a) b := by
    unfold m
    exact Finset.sum_nonneg fun i _ => jl_mi_nonneg r f ord i (some a) b
  have hmf (b : Option A) : m r f ord (some a) b ≤ fTot f a := by
    unfold m fTot
    exact Finset.sum_le_sum fun i _ => jl_mi_le_f r f ord a b i (hf.1 a i)
  have hf0 : 0 ≤ fTot f a := (hm0 none).trans (hmf none)
  have hf1 : fTot f a ≤ 1 := hf.2.2.1 a
  have hn : (Astar a).Nonempty := ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup' hn (fun b => m r f ord (some a) b)
  have hbe : beta r f ord a = m r f ord (some a) b := he
  have hb0 : 0 ≤ beta r f ord a := by rw [hbe]; exact hm0 b
  have hbf : beta r f ord a ≤ fTot f a := by rw [hbe]; exact hmf b
  have hmax (j : Option A) (hj : j ∈ Astar a) : m r f ord (some a) j ≤ beta r f ord a := by
    unfold beta
    exact Finset.le_sup' _ hj
  have hc := (claim3.1 (fTot f a) hf0 hf1).2.2.1
  have hpoint (j : Option A) (hj : j ∈ Astar a) :
      m r f ord (some a) j / beta r f ord a * g (fTot f a) (beta r f ord a) ≤
        g (fTot f a) (m r f ord (some a) j) := by
    by_cases hzero : beta r f ord a = 0
    · have hzero' : m r f ord (some a) j = 0 :=
        le_antisymm (hzero ▸ hmax j hj) (hm0 j)
      simp [hzero, hzero', g]
    · have hpos : 0 < beta r f ord a := lt_of_le_of_ne hb0 (Ne.symm hzero)
      let t := m r f ord (some a) j / beta r f ord a
      have ht0 : 0 ≤ t := div_nonneg (hm0 j) hb0
      have ht1 : t ≤ 1 := (div_le_one hpos).2 (hmax j hj)
      have hh := hc.2 (show beta r f ord a ∈ Icc 0 (fTot f a) from ⟨hb0, hbf⟩)
        (show (0:ℝ) ∈ Icc 0 (fTot f a) from ⟨le_rfl,hf0⟩)
        ht0 (sub_nonneg.mpr ht1) (show t + (1-t) = 1 by ring)
      simp only [smul_eq_mul] at hh
      rw [show t * beta r f ord a + (1-t)*0 = m r f ord (some a) j by
        dsimp [t]; rw [mul_zero, add_zero]; exact div_mul_cancel₀ _ hzero] at hh
      simpa only [g, sub_self, mul_zero, add_zero] using hh
  calc
    _ = ∑ j ∈ Astar a, m r f ord (some a) j / beta r f ord a * g (fTot f a) (beta r f ord a) := by
      unfold sA
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum hpoint
