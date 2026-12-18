-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_root_on_state
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:13:03.634886+00:00
-- url     : https://prove2.me/submissions/58f1cdc5-6f87-4d0f-8011-24d76463e0b2

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1
import Theorems.hex_8f.hex_ca.Thm_CarbonPricingTraffic_beckmann_convex_potential
import Theorems.hex_bc.hex_a7.Thm_CarbonPricingTraffic_externality_affine_on_state
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable

namespace CarbonPricingTraffic.R52

open PANetwork

theorem G_mono (N : PANetwork) (hN : N.WellFormed) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t)
    (x y : N.PFlow) (hx : x ∈ N.WEq hN s) (hy : y ∈ N.WEq hN t) : N.Gx y ≤ N.Gx x :=
  (lemma_4_1 (N.toInst hN) N.tau _ (beckmann_convex_potential N hN) N.pathExt
    (fun ip => List.sum_nonneg (by
      intro a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
      exact hN.2.2.2.2.2.1 e)) s t hs hst x y hx hy).1

theorem main (N : PANetwork) (hN : N.WellFormed) (B : ℝ)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1)) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ N.stateInterval hN S ℓ) (xa xb : N.PFlow)
    (hxa : xa ∈ N.WEq hN a) (hxb : xb ∈ N.WEq hN b) (hGa : B < N.Gx xa) (hGb : N.Gx xb ≤ B) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}
        (a + (N.Gx xa - B) / (N.Gx xa - N.Gx xb) * (b - a)) ∧
      ∀ x ∈ N.WEq hN (a + (N.Gx xa - B) / (N.Gx xa - N.Gx xb) * (b - a)), N.Gx x = B := by
  set Ga := N.Gx xa
  set Gb := N.Gx xb
  have hd : 0 < Ga - Gb := by linarith
  set θ0 := (Ga - B) / (Ga - Gb) with hθ0
  have hθpos : 0 < θ0 := div_pos (by linarith) hd
  have hθ1 : θ0 ≤ 1 := by rw [div_le_one hd]; linarith
  have hθd : θ0 * (Ga - Gb) = Ga - B := div_mul_cancel₀ _ hd.ne'
  set ls := a + θ0 * (b - a) with hls
  have hls' : ls = θ0 * b + (1 - θ0) * a := by rw [hls]; ring
  have hlsa : a ≤ ls := by rw [hls]; nlinarith
  have hlsb : ls ≤ b := by rw [hls]; nlinarith
  -- externality on [a, b]
  have haff : ∀ θ, 0 ≤ θ → θ ≤ 1 → ∀ x ∈ N.WEq hN (θ * b + (1 - θ) * a),
      N.Gx x = θ * Gb + (1 - θ) * Ga := fun θ h0 h1 x hx =>
    externality_affine_on_state N hN S ℓ b a (hsub ⟨hab, le_rfl⟩) (hsub ⟨le_rfl, hab⟩) θ h0 h1
      xb xa x hxb hxa hx
  have hroot : ∀ x ∈ N.WEq hN ls, N.Gx x = B := by
    intro x hx
    rw [hls'] at hx
    rw [haff θ0 hθpos.le hθ1 x hx]
    linarith
  refine ⟨⟨⟨le_trans ha hlsa, ?_⟩, fun s hs => ?_⟩, hroot⟩
  · obtain ⟨z, _, _, hz⟩ := lemma_5_2_qp_solvable N hN ls (le_trans ha hlsa)
    exact ⟨z.1, hz, (hroot z.1 hz).le⟩
  · obtain ⟨hs0, x, hx, hGx⟩ := hs
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge s a with hsa | hsa
    · have := G_mono N hN s a hs0 hsa x xa hx hxa
      linarith
    · have hba : a < b := lt_of_le_of_lt hsa (lt_of_lt_of_le hlt hlsb)
      set θ := (s - a) / (b - a)
      have hθ0' : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθb : θ * (b - a) = s - a := div_mul_cancel₀ _ (by linarith)
      have hθlt : θ < θ0 := by
        by_contra hc; push Not at hc
        have : θ0 * (b - a) ≤ θ * (b - a) := mul_le_mul_of_nonneg_right hc (by linarith)
        rw [hls] at hlt; linarith
      have hs' : s = θ * b + (1 - θ) * a := by linarith
      rw [hs'] at hx
      have := haff θ hθ0' (by linarith) x hx
      have h2 : θ * (Ga - Gb) < θ0 * (Ga - Gb) := mul_lt_mul_of_pos_right hθlt hd
      linarith

end CarbonPricingTraffic.R52

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (B : ℝ)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1)) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ N.stateInterval hN S ℓ) (xa xb : N.PFlow)
    (hxa : xa ∈ N.WEq hN a) (hxb : xb ∈ N.WEq hN b) (hGa : B < N.Gx xa) (hGb : N.Gx xb ≤ B) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}
        (a + (N.Gx xa - B) / (N.Gx xa - N.Gx xb) * (b - a)) ∧
      ∀ x ∈ N.WEq hN (a + (N.Gx xa - B) / (N.Gx xa - N.Gx xb) * (b - a)), N.Gx x = B :=
  CarbonPricingTraffic.R52.main N hN B S ℓ a b ha hab hsub xa xb hxa hxb hGa hGb
