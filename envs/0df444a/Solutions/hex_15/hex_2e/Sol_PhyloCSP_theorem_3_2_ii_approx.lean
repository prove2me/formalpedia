-- Prove2me | solution 1 for PhyloCSP.theorem_3_2_ii_approx
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:18:41.62906+00:00
-- url     : https://prove2.me/submissions/103aac75-acf6-4e5c-8b4e-e32ee8be1ab3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b9.hex_55.Thm_PhyloCSP_theorem_12_1

set_option autoImplicit false

open PhyloCSP

theorem solution (F : TreeTransformation) (hF : Consistent F) (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ G : TreeTransformation, (∃ m maxV : ℕ, IsMixtureOfBasic G m maxV) ∧
      ∀ (S : Finset ℕ), S.card ≤ k → ∀ P : Pattern ↥S,
        SamplingAC0.tvDist (F.law S P) (G.law S P) ≤ δ := by
  set k' := max k 3 with hk'
  set N : ℕ := ⌈(k'.choose 2 : ℝ) / δ⌉₊ + 1 with hNdef
  have hN : 1 ≤ N := by omega
  obtain ⟨G, m, -, hG, hd⟩ := theorem_12_1 F hF k' (le_max_right _ _) N hN
  refine ⟨G, ⟨m, 2 * N, hG⟩, fun S hS P => ?_⟩
  refine (hd S (hS.trans (le_max_left _ _)) P).trans ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hNpos]
  have h1 : (k'.choose 2 : ℝ) / δ ≤ N := by
    have := Nat.le_ceil ((k'.choose 2 : ℝ) / δ)
    have h2 : ((⌈(k'.choose 2 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ N := by
      rw [hNdef]; push_cast; linarith
    linarith
  rw [div_le_iff₀ hδ] at h1
  linarith
