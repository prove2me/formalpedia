-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1123
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:09:45.983634+00:00
-- url     : https://prove2.me/submissions/38ec49e0-14ab-495a-95c1-bd8767e37b92

import Theorems.hex_18.hex_c7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1123_b0
import Theorems.hex_33.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1123_b1
import Theorems.hex_9f.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1123_b2
import Theorems.hex_93.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1123_b3
import Theorems.hex_1c.hex_42.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1123
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1123 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1123_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1123_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1123_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1123_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1123 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1123 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
