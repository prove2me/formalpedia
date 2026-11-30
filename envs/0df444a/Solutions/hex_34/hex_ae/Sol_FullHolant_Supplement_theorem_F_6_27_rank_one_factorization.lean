-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_rank_one_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:55.772138+00:00
-- url     : https://prove2.me/submissions/35ebec2c-9263-4135-b920-f126fc06d80a

import Theorems.hex_4a.hex_88.Thm_FullHolant_Supplement_lemma_F_6_26

set_option autoImplicit false

open FullHolant.Supplement

theorem solution {n r : ℕ} (hr : 4 ≤ r) (F : (Fin n → Bool) → ℂ) (L R : Fin r → Fin n)
    (h : (Fin r → Bool) → ℂ)
    (hE : ∀ z, F z ≠ 0 → ∀ i, z (L i) = z (R i))
    (hF : ∀ z, (∀ i, z (L i) = z (R i)) → F z = h (fun i => z (L i)))
    (hnz : ∀ t, h t ≠ 0) (h0 : h (fun _ => false) = 1)
    (hrank : ∀ i j : Fin r, i ≠ j → ∃ (v₀ : Bool → ℂ) (v : Fin r → Bool → ℂ),
      ∀ t : Fin r → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k)) :
    ∃ ρ : Fin r → ℂ, (∀ i, ρ i ≠ 0) ∧
      ∀ z : Fin n → Bool, F z =
        ∏ i, (if z (L i) = z (R i) then (if z (L i) then ρ i else 1) else 0) := by
  obtain ⟨ρ, hρ, hfac⟩ := (lemma_F_6_26 r (by omega) h hnz h0 hrank).1 hr
  refine ⟨ρ, hρ, fun z => ?_⟩
  by_cases hz : ∀ i, z (L i) = z (R i)
  · rw [hF z hz, hfac]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [if_pos (hz i)]
  · push_neg at hz
    obtain ⟨i, hi⟩ := hz
    have hFz : F z = 0 := by
      by_contra hne
      exact hi (hE z hne i)
    rw [hFz]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
