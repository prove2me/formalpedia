-- Prove2me | solution 1 for HKOT23.BHH.projection_product_replacement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:32.657034+00:00
-- url     : https://prove2.me/submissions/06bc16c0-c81a-4533-a6f8-fb4322870f67

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {A : Type*} [NormedRing A]
    (P Q R X Y Z : A) (δ : ℝ) (hδ : δ ≤ 1)
    (hP : ‖P‖ ≤ 1) (hQR : ‖Q-R‖ ≤ 1)
    (hPX : ‖P-X‖ ≤ δ) (hQY : ‖Q-Y‖ ≤ δ) (hRZ : ‖R-Z‖ ≤ δ) :
    ‖P*(Q-R)‖ ≤ ‖X*(Y-Z)‖+5*δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hPX
  have hX : ‖X‖ ≤ 2 := by
    have hh := norm_add_le P (X-P)
    rw [add_sub_cancel, norm_sub_rev X P] at hh
    linarith
  have he : P*(Q-R)-X*(Y-Z)=(P-X)*(Q-R)+X*((Q-Y)-(R-Z)) := by
    noncomm_ring
  have hdiff : ‖P*(Q-R)-X*(Y-Z)‖ ≤ 5*δ := by
    rw [he]
    calc
      _ ≤ ‖(P-X)*(Q-R)‖+‖X*((Q-Y)-(R-Z))‖ := norm_add_le _ _
      _ ≤ ‖P-X‖*‖Q-R‖+‖X‖*‖(Q-Y)-(R-Z)‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ δ*1+2*(δ+δ) := add_le_add
        (mul_le_mul hPX hQR (norm_nonneg _) hδ0)
        (mul_le_mul hX ((norm_sub_le _ _).trans (add_le_add hQY hRZ))
          (norm_nonneg _) (by norm_num))
      _ = 5*δ := by ring
  have hh := norm_add_le (P*(Q-R)-X*(Y-Z)) (X*(Y-Z))
  rw [sub_add_cancel] at hh
  linarith
