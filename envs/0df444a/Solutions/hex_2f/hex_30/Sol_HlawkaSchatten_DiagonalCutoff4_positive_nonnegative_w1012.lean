-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1012
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:02:32.247057+00:00
-- url     : https://prove2.me/submissions/a6795bc2-02ae-4629-896c-008a9477c1a4

import Theorems.hex_eb.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s0
import Theorems.hex_97.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s1
import Theorems.hex_0e.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s2
import Theorems.hex_26.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s3
import Theorems.hex_51.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s4
import Theorems.hex_c7.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s5
import Theorems.hex_7c.hex_f3.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s6
import Theorems.hex_0e.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s7
import Theorems.hex_56.hex_bc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s8
import Theorems.hex_ce.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s9
import Theorems.hex_51.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_s10
import Theorems.hex_e7.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1012_box
import Theorems.hex_e7.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1012
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_nonnegative_w1012 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (2051/512 : ℝ) ≤ p) (hpb : p ≤ (8205/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29388737/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1012_s0 p A d hA hpa hpb X hX hsign
    hratio (by simpa using hsign)
  have h1 := rectangle_w1012_s1 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h0 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h0 i j hij).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1012_s2 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h1 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h1 i j hij).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_w1012_s3 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h2 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h2 i j hij).1; nlinarith only [hh,hmain i])
  have h4 := rectangle_w1012_s4 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h3 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h3 i j hij).1; nlinarith only [hh,hmain i])
  have h5 := rectangle_w1012_s5 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h4 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h4 i j hij).1; nlinarith only [hh,hmain i])
  have h6 := rectangle_w1012_s6 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h5 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h5 i j hij).1; nlinarith only [hh,hmain i])
  have h7 := rectangle_w1012_s7 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h6 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h6 i j hij).1; nlinarith only [hh,hmain i])
  have h8 := rectangle_w1012_s8 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h7 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h7 i j hij).1; nlinarith only [hh,hmain i])
  have h9 := rectangle_w1012_s9 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h8 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h8 i j hij).1; nlinarith only [hh,hmain i])
  have h10 := rectangle_w1012_s10 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h9 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h9 i j hij).1; nlinarith only [hh,hmain i])
  have h11 := rectangle_w1012_box p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h10 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h10 i j hij).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1012 p hpa hpb X h11

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (2051/512 : ℝ) ≤ p) (hpb : p ≤ (8205/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29388737/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1012 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
