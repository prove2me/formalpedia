-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1087
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:55:04.659202+00:00
-- url     : https://prove2.me/submissions/d7655a7e-383c-4e30-b1ee-1dd2b50c0bb7

import Theorems.hex_9a.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1087_b0
import Theorems.hex_ee.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1087_b1
import Theorems.hex_93.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1087_b2
import Theorems.hex_55.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1087_b3
import Theorems.hex_9f.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1087
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1087 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8279/2048 : ℝ) ≤ p) (hpb : p ≤ (1035/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148401731/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1087_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1087_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1087_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1087_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1087 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8279/2048 : ℝ) ≤ p) (hpb : p ≤ (1035/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148401731/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1087 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
