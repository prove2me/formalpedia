-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_centered_stripe_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:02:47.051855+00:00
-- url     : https://prove2.me/submissions/af78c773-6993-4723-98a2-2fa30267a9eb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_72.hex_cc.Thm_CirclePackingConstants_thirty_six_box_grid_localization_certificate
import Definitions.hex_6c.hex_b6.Def_CirclePacking36CenteredStripes

set_option autoImplicit false

private theorem outer_gap (N a b : ℕ) :
    CirclePacking36CenteredStripes.gap N a b ^ 2 ≤
      (2 * (|((a : ℤ) - b)|+1))^2 := by
  apply pow_le_pow_left₀
  · unfold CirclePacking36CenteredStripes.gap
    split_ifs <;> linarith [abs_nonneg ((a:ℤ)-b)]
  · unfold CirclePacking36CenteredStripes.gap
    split_ifs <;> linarith

theorem solution : ∃ m : ℕ, 0 < m ∧ CirclePacking36CenteredStripes.localizesAt m := by
  obtain ⟨m, hm, old⟩ := CirclePackingConstants.thirty_six_box_grid_localization_certificate
  refine ⟨m, hm, ?_⟩
  intro q hl hr hb ht hdist
  have hsep (i j : Fin 36) (hij : i ≠ j) :
      (12 * (m : ℤ))^2 <
        (|(q i).1.val - ((q j).1.val : ℤ)|+1)^2 +
        (|(q i).2.val - ((q j).2.val : ℤ)|+1)^2 := by
    have hx := outer_gap (60*m) (q i).1.val (q j).1.val
    have hy := outer_gap (60*m) (q i).2.val (q j).2.val
    nlinarith only [hx,hy,hdist i j hij]
  obtain ⟨f,hf⟩ := old q hl hb (Or.inl hr) hsep
  left
  intro a
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 6)))
    (t := Finset.univ.filter fun i : Fin 36 =>
      (26:ℤ) * (2 * |((q i).1.val : ℤ) - 12 * (m : ℤ) * a.val| + 1) ≤ 120 * (m : ℤ))
    (fun b => f (a,b)) (by
      intro b _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hn : 0 < (m:ℤ) := by exact_mod_cast hm
      have hbnd := (hf a b).1
      change 26 * (2 * |((q (f (a,b))).1.val : ℤ) - 12 * (m : ℤ) * a.val| + 1) ≤ 120 * (m : ℤ)
      omega) (by
      intro b _ c _ hbc
      exact congrArg Prod.snd (f.injective hbc))
  simpa using hcard

