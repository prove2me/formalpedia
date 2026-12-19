-- Prove2me | solution 1 for AutobidInapprox.approx_revenue_opt_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:14:52.451588+00:00
-- url     : https://prove2.me/submissions/4bb69573-83dd-4acf-8b8e-a1e9d76f291a

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_77.hex_85.Thm_AutobidInapprox_approx_equilibrium_revenue_near
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium
import Theorems.hex_4f.hex_ee.Thm_AutobidInapprox_equilibrium_optima_attained

noncomputable section
open Classical Filter Topology
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) :
    Tendsto (fun β : ℝ => sSup {w | ∃ m x, I.IsApproxEquilibrium β m x ∧ w = I.revenue m x})
        (𝓝[≥] 0) (𝓝 (sSup {w | ∃ m x, I.IsEquilibrium m x ∧ w = I.revenue m x})) ∧
      Tendsto (fun β : ℝ => sInf {w | ∃ m x, I.IsApproxEquilibrium β m x ∧ w = I.revenue m x})
        (𝓝[≥] 0) (𝓝 (sInf {w | ∃ m x, I.IsEquilibrium m x ∧ w = I.revenue m x})) := by
  set V : ℝ := ∑ _i : N, ∑ j : S, I.M * ∑ i' : N, I.val i' j
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j, max_self]
  have hM0 : 0 ≤ I.M := by linarith [hV.2.1]
  have hwb : ∀ β m x, I.IsApproxEquilibrium β m x → 0 ≤ I.revenue m x ∧ I.revenue m x ≤ V := by
    intro β m x h
    have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j => by
      unfold Instance.price; rw [heff]; exact le_max_left _ _
    have hpc : ∀ i j, I.price m i j ≤ I.M * ∑ i', I.val i' j := fun i j => by
      have hc0 : 0 ≤ I.M * ∑ i', I.val i' j :=
        mul_nonneg hM0 (Finset.sum_nonneg fun i' _ => hV.1 i' j)
      unfold Instance.price; rw [heff]
      refine max_le hc0 ?_
      unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨hc0, fun i' _ => ?_⟩
      unfold Instance.bid
      calc m i' * I.val i' j ≤ I.M * I.val i' j :=
            mul_le_mul_of_nonneg_right (h.1 i').2 (hV.1 i' j)
        _ ≤ I.M * ∑ i', I.val i' j := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ => hV.1 k j) (Finset.mem_univ i')) hM0
    unfold Instance.revenue
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (h.2.1 i j).1 (hp0 i j), Finset.sum_le_sum fun i _ => Finset.sum_le_sum
        fun j _ => ?_⟩
    calc x i j * I.price m i j ≤ 1 * I.price m i j :=
          mul_le_mul_of_nonneg_right (h.2.1 i j).2 (hp0 i j)
      _ ≤ I.M * ∑ i', I.val i' j := by rw [one_mul]; exact hpc i j
  set E := {w | ∃ m x, I.IsEquilibrium m x ∧ w = I.revenue m x}
  set A : ℝ → Set ℝ := fun β => {w | ∃ m x, I.IsApproxEquilibrium β m x ∧ w = I.revenue m x}
  obtain ⟨⟨m1, x1, h1, hmax⟩, ⟨m2, x2, h2, hmin⟩, _, _⟩ := equilibrium_optima_attained I hV hNR
  have hEsup : sSup E = I.revenue m1 x1 :=
    IsGreatest.csSup_eq ⟨⟨m1, x1, h1, rfl⟩, by rintro _ ⟨m, x, h, rfl⟩; exact hmax m x h⟩
  have hEinf : sInf E = I.revenue m2 x2 :=
    IsLeast.csInf_eq ⟨⟨m2, x2, h2, rfl⟩, by rintro _ ⟨m, x, h, rfl⟩; exact hmin m x h⟩
  have hsub : ∀ β, 0 ≤ β → ∀ w ∈ E, w ∈ A β := by
    rintro β hβ _ ⟨m, x, h, rfl⟩
    exact ⟨m, x, exact_is_approx_equilibrium I hV hNR β hβ m x h, rfl⟩
  have hbddA : ∀ β, BddAbove (A β) := fun β => ⟨V, by rintro _ ⟨m, x, h, rfl⟩; exact (hwb β m x h).2⟩
  have hbddA' : ∀ β, BddBelow (A β) := fun β => ⟨0, by rintro _ ⟨m, x, h, rfl⟩; exact (hwb β m x h).1⟩
  have hge0 : ∀ᶠ β in 𝓝[≥] (0 : ℝ), 0 ≤ β := self_mem_nhdsWithin
  have hsmall : ∀ δ > 0, ∀ᶠ β in 𝓝[≥] (0 : ℝ), β ≤ δ := fun δ hδ =>
    nhdsWithin_le_nhds (Iic_mem_nhds hδ)
  constructor
  · rw [hEsup]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [hge0] with β hβ
      exact lt_of_lt_of_le ha (le_csSup (hbddA β) (hsub β hβ _ ⟨m1, x1, h1, rfl⟩))
    · obtain ⟨δ, hδ, hnear⟩ := approx_equilibrium_revenue_near I hV hNR ((b - I.revenue m1 x1) / 2)
        (by linarith)
      filter_upwards [hge0, hsmall δ hδ] with β hβ0 hβδ
      have hle : sSup (A β) ≤ I.revenue m1 x1 + (b - I.revenue m1 x1) / 2 := by
        refine csSup_le ⟨_, hsub β hβ0 _ ⟨m1, x1, h1, rfl⟩⟩ ?_
        rintro _ ⟨m, x, h, rfl⟩
        obtain ⟨m', x', heq, habs⟩ := hnear β hβ0 hβδ m x h
        have := hmax m' x' heq
        have := (abs_le.1 habs).2
        linarith
      linarith
  · rw [hEinf]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨δ, hδ, hnear⟩ := approx_equilibrium_revenue_near I hV hNR ((I.revenue m2 x2 - a) / 2)
        (by linarith)
      filter_upwards [hge0, hsmall δ hδ] with β hβ0 hβδ
      have hle : I.revenue m2 x2 - (I.revenue m2 x2 - a) / 2 ≤ sInf (A β) := by
        refine le_csInf ⟨_, hsub β hβ0 _ ⟨m2, x2, h2, rfl⟩⟩ ?_
        rintro _ ⟨m, x, h, rfl⟩
        obtain ⟨m', x', heq, habs⟩ := hnear β hβ0 hβδ m x h
        have := hmin m' x' heq
        have := (abs_le.1 habs).1
        linarith
      linarith
    · filter_upwards [hge0] with β hβ
      exact lt_of_le_of_lt (csInf_le (hbddA' β) (hsub β hβ _ ⟨m2, x2, h2, rfl⟩)) hb
