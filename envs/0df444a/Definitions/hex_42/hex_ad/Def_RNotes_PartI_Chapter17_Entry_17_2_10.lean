-- Prove2me | Definitions.hex_42.hex_ad.Def_RNotes_PartI_Chapter17_Entry_17_2_10
-- name    : RNotes_PartI_Chapter17_Entry_17_2_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:43:09.026914+00:00
-- url     : https://prove2.me/theorems/42ad4a1c-e8ba-5b2b-8137-74c278d8fc5a
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_10
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_10 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.10

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.10.
The statement is the proposition `RNotes.PartI.Chapter17.e17210` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_10

open RNotes RNotes.PartI.Chapter17

local notation "E0" => RNotes.PartI.Chapter02.Euler251Products.E

private theorem f_eq_E0 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    RNotes.PartI.Chapter17.f x = E0 x := by
  have hab : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hab)
  simpa only [Complex.ofReal_re, RNotes.PartI.Chapter17.f] using h.symm

/-- Two degree-five theta dissections, in eta normalization.
The second is the half-lattice identity at the positive square root of q. -/
private theorem eta_pair (q g : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hg24 : g^24 = q) :
    let a := g * E0 q
    let b := g^2 * E0 (q^2)
    let c := g^5 * E0 (q^5)
    let d := g^10 * E0 (q^10)
    c*(a^4*d^2-b^2*c^4) = -4*a*b*d^5 ∧
      d*(b^4*c^2-d^4*a^2) = b*a*c^5 := by
  dsimp only
  let X := E0 q
  let Y := E0 (q^2)
  let Z := E0 (q^5)
  let W := E0 (q^10)
  have hA := RNotes.PartI.Chapter02.Euler251Products.euler_A q hq0 hq1
  change Z*(X^4*W^2-Y^2*Z^4) = -4*q*X*Y*W^5 at hA
  have hAg : Z*(X^4*W^2-Y^2*Z^4) = -4*g^24*X*Y*W^5 := by
    rw [hg24]
    exact hA
  let t := Real.sqrt q
  have ht0 : 0 < t := Real.sqrt_pos.2 hq0
  have ht2 : t^2 = q := Real.sq_sqrt hq0.le
  have ht1 : t < 1 := by
    by_contra! hh
    nlinarith only [ht2, hq1, hh, sq_nonneg (t-1)]
  have ht4 : t^4 = q^2 := by
    calc
      _ = (t^2)^2 := by ring
      _ = _ := by rw [ht2]
  have ht10 : t^10 = q^5 := by
    calc
      _ = (t^2)^5 := by ring
      _ = _ := by rw [ht2]
  have ht20 : t^20 = q^10 := by
    calc
      _ = (t^2)^10 := by ring
      _ = _ := by rw [ht2]
  have hB := RNotes.PartI.Chapter02.Euler251Products.euler_B t ht0 ht1
  rw [ht20, ht4, ht10, ht2] at hB
  change W*(Y^4*Z^2-q*W^4*X^2) = Y*X*Z^5 at hB
  have hBg : W*(Y^4*Z^2-g^24*W^4*X^2) = Y*X*Z^5 := by
    rw [hg24]
    exact hB
  constructor
  · change (g^5*Z)*((g*X)^4*(g^10*W)^2-(g^2*Y)^2*(g^5*Z)^4) =
      -4*(g*X)*(g^2*Y)*(g^10*W)^5
    linear_combination g^29*hAg
  · change (g^10*W)*((g^2*Y)^4*(g^5*Z)^2-(g^10*W)^4*(g*X)^2) =
      (g^2*Y)*(g*X)*(g^5*Z)^5
    linear_combination g^28*hBg

/-- The same two identities in the ratio coordinates
u = a/b, v = c/d, s = (b/d)^2. -/
private theorem pair_relations (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hA : c*(a^4*d^2-b^2*c^4) = -4*a*b*d^5)
    (hB : d*(b^4*c^2-d^4*a^2) = b*a*c^5) :
    let u := a/b
    let v := c/d
    (b/d)^2-1/(v/u)^2 = (u*v)^2*(v/u) ∧
      (v/u)^4-(b/d)^2 = (4/(u*v)^2)*(v/u) := by
  dsimp only
  let u := a/b
  let v := c/d
  change (b/d)^2-1/(v/u)^2 = (u*v)^2*(v/u) ∧
    (v/u)^4-(b/d)^2 = (4/(u*v)^2)*(v/u)
  constructor
  · have he : ((b/d)^2-1/(v/u)^2-(u*v)^2*(v/u)) *
        (b^2*c^2*d^3) = 0 := by
      calc
        _ = d*(b^4*c^2-d^4*a^2)-b*a*c^5 := by
          dsimp only [u, v]
          field_simp [ha, hb, hc, hd] <;> ring
        _ = 0 := by rw [hB, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc))
        (pow_ne_zero _ hd)))
  · have he : ((v/u)^4-(b/d)^2-(4/(u*v)^2)*(v/u)) *
        (a^4*c*d^4) = 0 := by
      calc
        _ = -(b^2)*(c*(a^4*d^2-b^2*c^4)+4*a*b*d^5) := by
          dsimp only [u, v]
          field_simp [ha, hb, hc, hd] <;> ring
        _ = 0 := by rw [hA]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hc) (pow_ne_zero _ hd)))

/-- Eliminate the shared middle eta quotient. This is an exact rational
identity, not a finite q-expansion test. -/
private theorem combine (p r t w s : ℝ)
    (hp : p ≠ 0) (hr : r ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0)
    (h1 : s-1/t^2 = p*t)
    (h2 : t^4-s = (4/p)*t)
    (h3 : s-1/w^4 = r/w)
    (h4 : w^2-s = (4/r)/w) :
    p*r+16/(p*r) = (t*w)^3+1/(t*w)^3-5*(t*w+1/(t*w)) := by
  have h12 : (s-1/t^2)*(t^4-s) = 4*t^2 := by
    rw [h1, h2]
    field_simp [hp] <;> ring
  have h34 : (s-1/w^4)*(w^2-s) = 4/w^2 := by
    rw [h3, h4]
    field_simp [hr, hw] <;> ring
  have hcross : (s-1/t^2)*(s-1/w^4)+(t^4-s)*(w^2-s) =
      t^4*w^2+1/(t^2*w^4)-5*t^2-5/w^2 := by
    calc
      _ = t^4*w^2+(1/t^2)*(1/w^4)-
          (t^4*(1/t^2)+w^2*(1/w^4))-
          ((s-1/t^2)*(t^4-s)+(s-1/w^4)*(w^2-s)) := by ring
      _ = _ := by
        rw [h12, h34]
        field_simp [ht, hw] <;> ring
  calc
    _ = (w/t)*((p*t)*(r/w)+((4/p)*t)*((4/r)/w)) := by
      field_simp [hp, hr, ht, hw] <;> ring
    _ = (w/t)*((s-1/t^2)*(s-1/w^4)+(t^4-s)*(w^2-s)) := by
      rw [h1, h2, h3, h4]
    _ = _ := by
      rw [hcross]
      field_simp [ht, hw] <;> ring

/-- Assemble the two consecutive degree-two dissections. -/
private theorem assemble (A B C D E F : ℝ)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0) (hF0 : F ≠ 0)
    (hA1 : D*(A^4*E^2-B^2*D^4) = -4*A*B*E^5)
    (hB1 : E*(B^4*D^2-E^4*A^2) = B*A*D^5)
    (hA2 : E*(B^4*F^2-C^2*E^4) = -4*B*C*F^5)
    (hB2 : F*(C^4*E^2-F^4*B^2) = C*B*E^5) :
    let u := A/C
    let v := D/F
    (u*v)^2+(4/(u*v))^2 = (v/u)^3+(u/v)^3-5*(v/u+u/v) := by
  let a := A/B
  let b := B/C
  let c := D/E
  let d := E/F
  let p := (a*c)^2
  let r := (b*d)^2
  let t := c/a
  let w := d/b
  let s := (B/E)^2
  have ha : a ≠ 0 := div_ne_zero hA0 hB0
  have hb : b ≠ 0 := div_ne_zero hB0 hC0
  have hc : c ≠ 0 := div_ne_zero hD0 hE0
  have hd : d ≠ 0 := div_ne_zero hE0 hF0
  have hp : p ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hc)
  have hr : r ≠ 0 := pow_ne_zero _ (mul_ne_zero hb hd)
  have ht : t ≠ 0 := div_ne_zero hc ha
  have hw : w ≠ 0 := div_ne_zero hd hb
  obtain ⟨h1, h2⟩ := pair_relations A B D E hA0 hB0 hD0 hE0 hA1 hB1
  change s-1/t^2 = p*t at h1
  change t^4-s = (4/p)*t at h2
  obtain ⟨h3', h4'⟩ := pair_relations B C E F hB0 hC0 hE0 hF0 hA2 hB2
  change (C/F)^2-1/w^2 = r*w at h3'
  change w^4-(C/F)^2 = (4/r)*w at h4'
  have hs : (C/F)^2 = s*w^2 := by
    dsimp only [s, w, b, d]
    field_simp [hB0, hC0, hE0, hF0] <;> ring
  have h3 : s-1/w^4 = r/w := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    calc
      _ = s*w^2-1/w^2 := by field_simp [hw] <;> ring
      _ = r*w := by rw [← hs]; exact h3'
      _ = _ := by field_simp [hw] <;> ring
  have h4 : w^2-s = (4/r)/w := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    calc
      _ = w^4-s*w^2 := by ring
      _ = (4/r)*w := by rw [← hs]; exact h4'
      _ = _ := by field_simp [hr, hw] <;> ring
  have hU : A/C = a*b := by
    dsimp only [a, b]
    field_simp [hB0, hC0] <;> ring
  have hV : D/F = c*d := by
    dsimp only [c, d]
    field_simp [hE0, hF0] <;> ring
  have hP : (a*b*(c*d))^2 = p*r := by
    dsimp only [p, r]
    ring
  have h16 : (4/(a*b*(c*d)))^2 = 16/(p*r) := by
    rw [div_pow, hP]
    norm_num
  have hT : (c*d)/(a*b) = t*w := by
    dsimp only [t, w]
    field_simp [ha, hb] <;> ring
  have hTi : (a*b)/(c*d) = 1/(t*w) := by
    dsimp only [t, w]
    field_simp [ha, hb, hc, hd] <;> ring
  dsimp only
  rw [hU, hV, hP, h16, hT, hTi]
  simpa only [div_pow, one_pow] using
    (combine p r t w s hp hr ht hw h1 h2 h3 h4)

/-- Entry 17.2.10: `e17210` holds for all parameters. -/
theorem entry_17_2_10 (q : ℝ) : RNotes.PartI.Chapter17.e17210 q := by
  unfold RNotes.PartI.Chapter17.e17210
  intro hq
  rcases (show 0 < q ∧ q < 1 from hq) with ⟨hq0, hq1⟩
  let g : ℝ := q^((1:ℝ)/24)
  have hg0 : 0 < g := Real.rpow_pos_of_pos hq0 _
  have hg24 : g^24 = q := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hg3 : g^3 = q^((3:ℝ)/24) := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hg15 : g^15 = q^((15:ℝ)/24) := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hq2 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq4 : q^4 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq20 : q^20 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have he1 : E0 q ≠ 0 := by
    simpa only [pow_one] using
      (RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 1 (by decide))
  have he2 := RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 2 (by decide)
  have he4 := RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 4 (by decide)
  have he5 := RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 5 (by decide)
  have he10 := RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 10 (by decide)
  have he20 := RNotes.PartI.Chapter02.Euler251Products.E_ne q hq0 hq1 20 (by decide)
  let A := g*E0 q
  let B := g^2*E0 (q^2)
  let C := g^4*E0 (q^4)
  let D := g^5*E0 (q^5)
  let E := g^10*E0 (q^10)
  let F := g^20*E0 (q^20)
  have hA0 : A ≠ 0 := mul_ne_zero hg0.ne' he1
  have hB0 : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0.ne') he2
  have hC0 : C ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0.ne') he4
  have hD0 : D ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0.ne') he5
  have hE0 : E ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0.ne') he10
  have hF0 : F ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0.ne') he20
  obtain ⟨hA1, hB1⟩ := eta_pair q g hq0 hq1 hg24
  change D*(A^4*E^2-B^2*D^4) = -4*A*B*E^5 at hA1
  change E*(B^4*D^2-E^4*A^2) = B*A*D^5 at hB1
  have hg24' : (g^2)^24 = q^2 := by
    calc
      _ = (g^24)^2 := by ring
      _ = _ := by rw [hg24]
  obtain ⟨hA2, hB2⟩ := eta_pair (q^2) (g^2) (pow_pos hq0 2) hq2 hg24'
  rw [show (g^2)^2=g^4 by ring, show (g^2)^5=g^10 by ring,
    show (g^2)^10=g^20 by ring,
    show (q^2)^2=q^4 by ring, show (q^2)^5=q^10 by ring,
    show (q^2)^10=q^20 by ring] at hA2 hB2
  change E*(B^4*F^2-C^2*E^4) = -4*B*C*F^5 at hA2
  change F*(C^4*E^2-F^4*B^2) = C*B*E^5 at hB2
  let u := set3u q 4
  let v := set3v q 4
  change (u*v)^2+(4/(u*v))^2 = (v/u)^3+(u/v)^3-5*(v/u+u/v)
  have hu : u = A/C := by
    calc
      u = f q/(q^((3:ℝ)/24)*f (q^4)) := by norm_num [u, set3u, rp]
      _ = E0 q/(g^3*E0 (q^4)) := by
        rw [← hg3, f_eq_E0 q hq0 hq1, f_eq_E0 (q^4) (pow_pos hq0 _) hq4]
      _ = A/C := by
        dsimp only [A, C]
        field_simp [hg0.ne', he4] <;> ring
  have hv : v = D/F := by
    calc
      v = f (q^5)/(q^((15:ℝ)/24)*f (q^20)) := by norm_num [v, set3v, rp]
      _ = E0 (q^5)/(g^15*E0 (q^20)) := by
        rw [← hg15, f_eq_E0 (q^5) (pow_pos hq0 _) hq5,
          f_eq_E0 (q^20) (pow_pos hq0 _) hq20]
      _ = D/F := by
        dsimp only [D, F]
        field_simp [hg0.ne', he20] <;> ring
  rw [hu, hv]
  exact assemble A B C D E F hA0 hB0 hC0 hD0 hE0 hF0 hA1 hB1 hA2 hB2

end RNotes.PartI.Chapter17.Entry_17_2_10


