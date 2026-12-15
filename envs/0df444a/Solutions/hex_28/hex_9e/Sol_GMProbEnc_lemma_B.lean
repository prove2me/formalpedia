-- Prove2me | solution 1 for GMProbEnc.lemma_B
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:52:02.489741+00:00
-- url     : https://prove2.me/submissions/62bfc533-9ae7-4b59-9e1d-ae7d4b7585ea

import Mathlib
import Definitions.hex_31.hex_05.Def_GMProbEnc_Basic

set_option autoImplicit false

open Polynomial

open Classical in
theorem solution {α V : Type} (M : Finset α) (p : α → ℝ)
    (hp0 : ∀ m ∈ M, 0 ≤ p m) (hp1 : ∑ m ∈ M, p m = 1)
    (f : α → V) (r : α → V → ℝ) (hr0 : ∀ m v, 0 ≤ r m v)
    (hr1 : ∀ (m : α) (T : Finset V), ∑ v ∈ T, r m v ≤ 1) (pE : ℝ)
    (hpE : ∀ v : V, ∑ m ∈ M.filter (fun m => f m = v), p m ≤ pE)
    (ε : ℝ) (hε : 0 < ε) (μ : α) (hμ : μ ∈ M)
    (hsucc : ∑ m ∈ M, p m * r m (f m) > pE + ε) :
    ∑ m ∈ M.filter (fun m => ∃ v : V, |r m v - r μ v| > ε ^ 2 / 10), p m > ε / 10 := by
  classical
  let Δ : ℝ := ε ^ 2 / 10
  let P : α → Prop := fun m => ∃ v : V, |r m v - r μ v| > Δ
  let B : Finset α := M.filter P
  let G : Finset α := M.filter (fun m => ¬ P m)
  change ∑ m ∈ B, p m > ε / 10
  let S : ℝ := ∑ m ∈ M, p m * r m (f m)

  have hr_le_one : ∀ m ∈ M, r m (f m) ≤ 1 := by
    intro m hm
    have h := hr1 m {f m}
    simpa using h

  have hpE_nonneg : 0 ≤ pE := by
    have hmem : μ ∈ M.filter (fun m => f m = f μ) := by
      simp [hμ]
    have hnonneg : 0 ≤ ∑ m ∈ M.filter (fun m => f m = f μ), p m :=
      Finset.sum_nonneg (fun m hm => hp0 m (Finset.mem_filter.mp hm).1)
    exact le_trans hnonneg (hpE (f μ))

  have hS_le_one : S ≤ 1 := by
    dsimp [S]
    calc ∑ m ∈ M, p m * r m (f m) ≤ ∑ m ∈ M, p m * 1 := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          exact mul_le_mul_of_nonneg_left (hr_le_one m hm) (hp0 m hm)
      _ = 1 := by simpa using hp1

  have hε1 : ε < 1 := by
    dsimp [S] at hS_le_one
    linarith [hsucc, hpE_nonneg, hS_le_one]

  have hB_le_one : ∑ m ∈ B, p m * r m (f m) ≤ ∑ m ∈ B, p m := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hmM : m ∈ M := (Finset.mem_filter.mp hm).1
    simpa [mul_one] using mul_le_mul_of_nonneg_left (hr_le_one m hmM) (hp0 m hmM)

  have hclose : ∀ m ∈ G, ∀ v : V, r m v ≤ r μ v + Δ := by
    intro m hm v
    have hnot : ¬ P m := (Finset.mem_filter.mp hm).2
    have habs : |r m v - r μ v| ≤ Δ := by
      by_contra hcon
      exact hnot ⟨v, lt_of_not_ge hcon⟩
    have h := (abs_le.mp habs).2
    linarith

  have hG_mass_le : ∑ m ∈ G, p m ≤ 1 := by
    calc ∑ m ∈ G, p m ≤ ∑ m ∈ M, p m := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ M)
            (fun m hm _ => hp0 m hm)
      _ = 1 := hp1

  have hSG_le :
      ∑ m ∈ G, p m * r m (f m) ≤ ∑ m ∈ G, p m * r μ (f m) + Δ := by
    have hΔnonneg : 0 ≤ Δ := by dsimp [Δ]; positivity
    calc ∑ m ∈ G, p m * r m (f m)
        ≤ ∑ m ∈ G, p m * (r μ (f m) + Δ) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM : m ∈ M := (Finset.mem_filter.mp hm).1
          exact mul_le_mul_of_nonneg_left (hclose m hm (f m)) (hp0 m hmM)
      _ = ∑ m ∈ G, (p m * r μ (f m) + p m * Δ) := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          ring
      _ = ∑ m ∈ G, p m * r μ (f m) + ∑ m ∈ G, p m * Δ := by
          rw [Finset.sum_add_distrib]
      _ = ∑ m ∈ G, p m * r μ (f m) + Δ * ∑ m ∈ G, p m := by
          rw [mul_comm Δ, ← Finset.sum_mul]
      _ ≤ ∑ m ∈ G, p m * r μ (f m) + Δ := by
          have := mul_le_mul_of_nonneg_left hG_mass_le hΔnonneg
          linarith

  have hU : ∑ m ∈ M, p m * r μ (f m) ≤ pE := by
    have hmap : ∀ m ∈ M, f m ∈ M.image f := by
      intro m hm
      exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
    have hfib := Finset.sum_fiberwise_of_maps_to hmap
      (fun m => p m * r μ (f m))
    rw [← hfib]
    calc ∑ v ∈ M.image f, ∑ m ∈ M.filter (fun m => f m = v), p m * r μ (f m)
        = ∑ v ∈ M.image f,
            (∑ m ∈ M.filter (fun m => f m = v), p m) * r μ v := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          calc ∑ m ∈ M.filter (fun m => f m = v), p m * r μ (f m)
              = ∑ m ∈ M.filter (fun m => f m = v), p m * r μ v := by
                refine Finset.sum_congr rfl (fun m hm => ?_)
                have hfv : f m = v := (Finset.mem_filter.mp hm).2
                rw [hfv]
          _ = (∑ m ∈ M.filter (fun m => f m = v), p m) * r μ v := by
                rw [Finset.sum_mul]
      _ ≤ ∑ v ∈ M.image f, pE * r μ v := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hmass_le : (∑ m ∈ M.filter (fun m => f m = v), p m) ≤ pE := hpE v
          exact mul_le_mul_of_nonneg_right hmass_le (hr0 μ v)
      _ = pE * ∑ v ∈ M.image f, r μ v := by
          rw [Finset.mul_sum]
      _ ≤ pE * 1 := by
          have hsum_r_le : ∑ v ∈ M.image f, r μ v ≤ 1 := by
            simpa using hr1 μ (M.image f)
          exact mul_le_mul_of_nonneg_left hsum_r_le hpE_nonneg
      _ = pE := by ring

  have hUG_le : ∑ m ∈ G, p m * r μ (f m) ≤ pE := by
    calc ∑ m ∈ G, p m * r μ (f m)
        ≤ ∑ m ∈ M, p m * r μ (f m) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ M) ?_
          intro m hm _
          exact mul_nonneg (hp0 m hm) (hr0 μ (f m))
      _ ≤ pE := hU

  have hSG_le_pE : ∑ m ∈ G, p m * r m (f m) ≤ pE + Δ := by
    linarith [hSG_le, hUG_le]

  have hsplit : ∑ m ∈ B, p m * r m (f m) + ∑ m ∈ G, p m * r m (f m) = S := by
    dsimp [B, G, S]
    exact Finset.sum_filter_add_sum_filter_not M P (fun m => p m * r m (f m))

  have hS_le : S ≤ pE + Δ + ∑ m ∈ B, p m := by
    linarith [hsplit, hB_le_one, hSG_le_pE]

  have hpB_gt : ∑ m ∈ B, p m > ε - Δ := by
    linarith [hsucc, hS_le]

  have hDelta_le : Δ ≤ ε / 10 := by
    dsimp [Δ]
    nlinarith [hε, hε1]

  have hgap : ε / 10 ≤ ε - Δ := by
    linarith [hDelta_le, hε]

  exact lt_of_le_of_lt hgap hpB_gt
