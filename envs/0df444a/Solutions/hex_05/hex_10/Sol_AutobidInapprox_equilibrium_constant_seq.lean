-- Prove2me | solution 1 for AutobidInapprox.equilibrium_constant_seq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:06:30.465895+00:00
-- url     : https://prove2.me/submissions/626fd8bc-dd49-43bb-90d7-ede84bacbf1b

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β) :
    I.IsSecondPriceSeq T β (fun _ => m) (fun _ => x) ∧
      I.seqRevenue T (fun _ => m) (fun _ => x) = I.revenue m x ∧
      I.seqWelfare T (fun _ => x) = I.welfare x := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]
    exact max_eq_right ((Finset.le_fold_max 0).2 (Or.inl le_rfl))
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  -- averaging a constant over the T rounds
  have havg : ∀ c : ℝ, (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
  refine ⟨⟨hT, fun t _ => ⟨hm, hx, fun i j h => (htop i j h).1, fun j => ?_⟩, fun i => ?_⟩, ?_, ?_⟩
  · rcases (hfull j).1.lt_or_eq with hlt | heq1
    · exfalso
      -- some top bidder exists; its reserve is 0, contradicting the clause
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact heq1
  · rw [havg, havg]
    have := hros i
    simp only [hprice] at this
    linarith
  · unfold Instance.seqRevenue Instance.revenue
    rw [havg]; simp only [hprice]
  · unfold Instance.seqWelfare Instance.welfare
    rw [havg]
