-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1085
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:54:49.55859+00:00
-- url     : https://prove2.me/submissions/79fb77fb-7fd4-4030-b545-77c16aa3dd4c

import Theorems.hex_a3.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1085_b0
import Theorems.hex_76.hex_36.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1085_b1
import Theorems.hex_ea.hex_32.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1085_b2
import Theorems.hex_5e.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1085_b3
import Theorems.hex_ae.hex_1e.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1085
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1085 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8277/2048 : ℝ) ≤ p) (hpb : p ≤ (4139/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148362793/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1085_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1085_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1085_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1085_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1085 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8277/2048 : ℝ) ≤ p) (hpb : p ≤ (4139/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148362793/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1085 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
