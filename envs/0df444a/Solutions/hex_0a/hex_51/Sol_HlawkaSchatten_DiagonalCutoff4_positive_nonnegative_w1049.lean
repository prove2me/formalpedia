-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1049
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:54:34.35488+00:00
-- url     : https://prove2.me/submissions/b8251d8c-acd7-40be-ad05-5d0b88bd0f5e

import Theorems.hex_e9.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1049_b0
import Theorems.hex_6e.hex_c7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1049_b1
import Theorems.hex_6e.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1049_b2
import Theorems.hex_ff.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1049_b3
import Theorems.hex_3d.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1049
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1049 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8241/2048 : ℝ) ≤ p) (hpb : p ≤ (4121/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147662441/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1049_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1049_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1049_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1049_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1049 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8241/2048 : ℝ) ≤ p) (hpb : p ≤ (4121/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147662441/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1049 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
