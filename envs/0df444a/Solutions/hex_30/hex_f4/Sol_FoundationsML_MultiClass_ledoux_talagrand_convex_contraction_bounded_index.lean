-- Prove2me | solution 1 for FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_bounded_index
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:06:47.864478+00:00
-- url     : https://prove2.me/submissions/c147c780-9415-4aa6-8d29-44ba879ea54e

import Mathlib
import Theorems.hex_34.hex_eb.Thm_FoundationsML_MultiClass_ledoux_talagrand_convex_contraction_comparison

open Finset

theorem solution {n : ℕ} (T : Set (Fin n → ℝ)) (hT : Bornology.IsBounded T) (hne : T.Nonempty)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0)
    (G : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ G) (hm : Monotone G) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (⨆ t : T, ∑ i, (if s i then 1 else -1) * φ i ((t : Fin n → ℝ) i)) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (⨆ t : T, ∑ i, (if s i then 1 else -1) * (t : Fin n → ℝ) i) := by
  classical
  haveI : Nonempty T := hne.to_subtype
  obtain ⟨R, hR⟩ := hT.exists_norm_le
  have hcoord : ∀ t ∈ T, ∀ i, |t i| ≤ R := fun t ht i =>
    ((Real.norm_eq_abs (t i)) ▸ norm_le_pi_norm t i).trans (hR t ht)
  set a : (Fin n → Bool) → (Fin n → ℝ) → ℝ := fun s t => ∑ i, (if s i then 1 else -1) * φ i (t i)
  set b : (Fin n → Bool) → (Fin n → ℝ) → ℝ := fun s t => ∑ i, (if s i then 1 else -1) * t i
  have hsgn : ∀ (s : Fin n → Bool) i (x : ℝ), |(if s i then (1 : ℝ) else -1) * x| = |x| := by
    intro s i x; split_ifs <;> simp
  have habd : ∀ s, BddAbove (Set.range fun t : T => a s t) := fun s => by
    refine ⟨∑ _i : Fin n, R, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    rw [hsgn]
    have := hφ i (t.1 i) 0; rw [hφ0, sub_zero, sub_zero] at this
    exact this.trans (hcoord t.1 t.2 i)
  have hbbd : ∀ s, BddAbove (Set.range fun t : T => b s t) := fun s => by
    refine ⟨∑ _i : Fin n, R, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    rw [hsgn]; exact hcoord t.1 t.2 i
  have hGc : Continuous G := by
    have := hc.continuousOn_interior
    rw [interior_univ] at this
    exact continuousOn_univ.1 this
  -- for every δ > 0, the inequality holds with A_s - δ
  have key : ∀ δ > 0, (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, G ((⨆ t : T, a s t) - δ) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, G (⨆ t : T, b s t) := by
    intro δ hδ
    have hex : ∀ s, ∃ t : T, (⨆ t : T, a s t) - δ < a s t := fun s =>
      exists_lt_of_lt_ciSup (by linarith)
    choose ts hts using hex
    let F : Finset (Fin n → ℝ) := univ.image fun s => (ts s : Fin n → ℝ)
    have hFT : ∀ x ∈ F, x ∈ T := by
      intro x hx; simp only [F, mem_image, mem_univ, true_and] at hx
      obtain ⟨s, rfl⟩ := hx; exact (ts s).2
    have hFne : Nonempty F := ⟨⟨_, mem_image_of_mem _ (mem_univ (fun _ => true))⟩⟩
    have hLT := FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_comparison
      (ι := F) (fun j => (j : Fin n → ℝ)) φ hφ hφ0 G hc hm
    refine le_trans ?_ (hLT.trans ?_)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hm ?_) (by positivity)
      refine le_trans (hts s).le ?_
      exact le_sup' (fun j : F => ∑ i, (if s i then 1 else -1) * φ i ((j : Fin n → ℝ) i))
        (mem_univ ⟨_, mem_image_of_mem _ (mem_univ s)⟩)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hm ?_) (by positivity)
      refine sup'_le _ _ fun j _ => ?_
      exact le_ciSup (f := fun t : T => b s t) (hbbd s) ⟨j.1, hFT j.1 j.2⟩
  -- let δ → 0
  have hlim : Filter.Tendsto (fun δ : ℝ => (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, G ((⨆ t : T, a s t) - δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, G (⨆ t : T, a s t))) := by
    have hcont : Continuous (fun δ : ℝ => (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, G ((⨆ t : T, a s t) - δ)) := by
      fun_prop
    have := hcont.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
