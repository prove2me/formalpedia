-- Prove2me | solution 1 for FourCubes.ordered_solution_preimage
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-11T19:32:56.019596+00:00
-- url     : https://prove2.me/submissions/747d571e-81e8-463e-b80b-4cc3c6c55a6c

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
import Definitions.hex_b1.hex_91.Def_FourCubes_Ordered
import Definitions.hex_4e.hex_53.Def_FourCubes_EisensteinNorm
import Theorems.hex_ed.hex_75.Thm_FourCubes_formula_of_recovered_cubic
import Theorems.hex_cb.hex_90.Thm_FourCubes_Recovery_exists_good_order
import Theorems.hex_3d.hex_f2.Thm_FourCubes_Recovery_exists_cubic_direction
import Theorems.hex_c1.hex_82.Thm_FourCubes_Recovery_exists_lift

set_option autoImplicit false


/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}







private theorem cubeSum_rotate [CommRing R] (q : Quadruple R) :
    q.rotate.cubeSum = q.cubeSum := by
  simp only [rotate, cubeSum]
  ring

private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring





end Quadruple



section Formula

variable {R : Type*} [CommRing R]


























































end Formula




















private theorem formula_zero_scale (p : Parameters ℤ) :
    formula { p with k := 0 } = ⟨0, 0, 0, 0⟩ := by
  ext <;> simp [formula, Quadruple.scale]
end FourCubes


/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes





private theorem igcd_nonneg (a b : ℤ) : 0 ≤ igcd a b := Int.natCast_nonneg _

private theorem igcd_left (a b : ℤ) : igcd a b ∣ a := Int.gcd_dvd_left a b

private theorem igcd_right (a b : ℤ) : igcd a b ∣ b := Int.gcd_dvd_right a b

private theorem dvd_igcd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ igcd a b :=
  Int.dvd_coe_gcd ha hb

private theorem dvd_igcd_iff {d a b : ℤ} : d ∣ igcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨h.trans (igcd_left a b), h.trans (igcd_right a b)⟩,
    fun h => dvd_igcd h.1 h.2⟩


















namespace Quadruple



private theorem dvd_content_iff {d : ℤ} {q : Quadruple ℤ} :
    d ∣ q.content ↔ d ∣ q.x ∧ d ∣ q.y ∧ d ∣ q.z ∧ d ∣ q.w := by
  simp only [content, dvd_igcd_iff, and_assoc]

private theorem content_nonneg (q : Quadruple ℤ) : 0 ≤ q.content := igcd_nonneg _ _

private theorem content_pos {q : Quadruple ℤ} (h : q ≠ ⟨0, 0, 0, 0⟩) : 0 < q.content := by
  have hn : Int.gcd (igcd q.x q.y) (igcd q.z q.w) ≠ 0 := by
    intro he
    obtain ⟨h1,h2⟩ := Int.gcd_eq_zero_iff.mp he
    have hxy : q.x.gcd q.y = 0 := by
      unfold igcd at h1
      exact_mod_cast h1
    have hzw : q.z.gcd q.w = 0 := by
      unfold igcd at h2
      exact_mod_cast h2
    obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hxy
    obtain ⟨hz, hw⟩ := Int.gcd_eq_zero_iff.mp hzw
    exact h (Quadruple.ext hx hy hz hw)
  unfold content igcd
  exact_mod_cast Nat.pos_of_ne_zero hn

private theorem content_scale (q : Quadruple ℤ) (m : ℤ) (hm : 0 ≤ m) :
    (q.scale m).content = m * q.content := by
  simp only [scale, content, igcd, Int.gcd_mul_left, Nat.cast_mul,
    Int.natAbs_of_nonneg hm]

end Quadruple

namespace Recovery























private theorem p_pos {v : Triple ℤ} (hh : 0 < height v) : 0 < p v := by
  unfold height at hh
  have hne : v.a - v.b ≠ 0 := by omega
  have hsq : 0 < (v.a - v.b) ^ 2 := sq_pos_of_ne_zero hne
  have heq : 4 * p v = (v.a-v.b)^2+3*(v.a+v.b)^2 := by
    unfold p Eisenstein.norm
    ring
  have h4 : 0 < 4 * p v := heq.symm ▸
    add_pos_of_pos_of_nonneg hsq (mul_nonneg (by decide) (sq_nonneg _))
  omega















end Recovery
end FourCubes


namespace FourCubes
namespace Quadruple

private theorem scale_scale {R : Type*} [CommRing R] (x : Quadruple R) (a b : R) :
    (x.scale b).scale a = x.scale (a*b) := by
  ext <;> simp only [scale, mul_assoc]

private theorem scale_rotate {R : Type*} [CommRing R] (x : Quadruple R) (a : R) :
    x.rotate.scale a = (x.scale a).rotate := rfl

private theorem rotate_three {R : Type*} (x : Quadruple R) : x.rotate.rotate.rotate = x := by
  cases x
  rfl

private theorem scale_injective {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    {x y : Quadruple R} (h : x.scale a = y.scale a) : x=y :=
  Quadruple.ext
    (mul_left_cancel₀ ha (congrArg Quadruple.x h))
    (mul_left_cancel₀ ha (congrArg Quadruple.y h))
    (mul_left_cancel₀ ha (congrArg Quadruple.z h))
    (mul_left_cancel₀ ha (congrArg Quadruple.w h))

private theorem content_scale_natAbs (q : Quadruple ℤ) (m : ℤ) :
    (q.scale m).content = (m.natAbs : ℤ) * q.content := by
  simp only [scale, content, igcd, Int.gcd_mul_left, Nat.cast_mul, Int.natAbs_natCast]

private theorem content_rotate (q : Quadruple ℤ) : q.rotate.content = q.content := by
  apply Int.dvd_antisymm q.rotate.content_nonneg q.content_nonneg
  · obtain ⟨hx,hz,hw,hy⟩ := dvd_content_iff.mp (dvd_refl q.rotate.content)
    exact dvd_content_iff.mpr ⟨hx,hy,hz,hw⟩
  · obtain ⟨hx,hy,hz,hw⟩ := dvd_content_iff.mp (dvd_refl q.content)
    exact dvd_content_iff.mpr ⟨hx,hz,hw,hy⟩

end Quadruple

namespace Recovery

private theorem primitive_reduction (x : Quadruple ℤ)
    (hn : x ≠ ⟨0,0,0,0⟩) (hx : x.cubeSum=0) :
    ∃ q : Quadruple ℤ, q.scale x.content=x ∧ q.content=1 ∧ q.cubeSum=0 := by
  let m := x.content
  have hm := Quadruple.content_pos hn
  obtain ⟨hxD,hyD,hzD,hwD⟩ := Quadruple.dvd_content_iff.mp (dvd_refl m)
  let q : Quadruple ℤ := ⟨x.x/m,x.y/m,x.z/m,x.w/m⟩
  have heq : q.scale m = x :=
    Quadruple.ext (Int.mul_ediv_cancel_of_dvd hxD) (Int.mul_ediv_cancel_of_dvd hyD)
      (Int.mul_ediv_cancel_of_dvd hzD) (Int.mul_ediv_cancel_of_dvd hwD)
  have hprim : q.content=1 := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    rw [← Quadruple.content_scale q m (le_of_lt hm), heq, mul_one]
  have hsum : m^3*q.cubeSum=0 := by rw [← Quadruple.cubeSum_scale,heq,hx]
  exact ⟨q,heq,hprim,(mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (ne_of_gt hm))⟩

private theorem sign_mul_self_natAbs (b : ℤ) (h : b ≠ 0) : b*b.sign=(b.natAbs : ℤ) := by
  rcases lt_or_gt_of_ne h with hn | hp
  · have H : (b.natAbs : ℤ) = -b := by
      simpa using Int.natAbs_of_nonneg (a := -b) (by omega)
    rw [H,Int.sign_eq_neg_one_of_neg hn]
    ring
  · rw [Int.natAbs_of_nonneg (le_of_lt hp),Int.sign_eq_one_of_pos hp,mul_one]

private theorem sign_square (b : ℤ) (h : b ≠ 0) : b.sign*b.sign=1 := by
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [Int.sign_eq_neg_one_of_neg hn]
    norm_num
  · rw [Int.sign_eq_one_of_pos hp,one_mul]

private theorem good_order_preimage (x : Quadruple ℤ) (hprim : x.content=1)
    (hx : x.cubeSum=0) (ho : GoodOrder x) (M : ℤ) :
    ∃ P : Parameters ℤ, formula P=x.scale M := by
  obtain ⟨v,hh,h3,hv,heq⟩ := exists_cubic_direction x hx ho
  let B := -x.y-x.w
  have hB : B ≠ 0 := by
    intro hb
    exact ho.2.2 (by
      have h := ho.2.1
      change x.x+x.z ≡ B [ZMOD 3] at h
      simpa [hb] using h)
  let D := (cubic v).content
  let H := height v * p v
  have hH : 0 < H := mul_pos hh (p_pos hh)
  change (cubic v).scale B = x.scale H at heq
  have hcontent : (B.natAbs : ℤ) * D = H := by
    have h := congrArg Quadruple.content heq
    rw [Quadruple.content_scale_natAbs, Quadruple.content_scale x H (le_of_lt hH),
      hprim,mul_one] at h
    exact h
  have hD : D ≠ 0 := by
    intro h
    rw [h,mul_zero] at hcontent
    omega
  have hbD : B*(D*B.sign) = H := by
    calc
      _ = (B*B.sign)*D := by ring
      _ = _ := by rw [sign_mul_self_natAbs B hB,hcontent]
  have hF : cubic v = (x.scale B.sign).scale D := by
    apply Quadruple.scale_injective hB
    rw [heq, Quadruple.scale_scale, Quadruple.scale_scale, mul_assoc, hbD]
  obtain ⟨P,hR,hDP,hk⟩ := exists_lift v hv hh h3 (M*B.sign)
  have hrecovery : cubic (recoveryVector P) = (x.scale B.sign).scale P.D := by
    rw [hR, show P.D = D from hDP]
    exact hF
  refine ⟨P,?_⟩
  have hDP0 : P.D ≠ 0 := by rw [hDP]; exact hD
  rw [formula_of_recovered_cubic P (x.scale B.sign) hDP0 hrecovery]
  rw [hk,Quadruple.scale_scale,mul_assoc,sign_square B hB,mul_one]

end Recovery





end FourCubes

open FourCubes

theorem solution (x : Quadruple ℤ) (hx : x.cubeSum=0) :
    ∃ P : Parameters ℤ,
      formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x := by
  by_cases h0 : x=⟨0,0,0,0⟩
  · let P : Parameters ℤ := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
    exact ⟨{P with k:=0}, Or.inl ((formula_zero_scale P).trans h0.symm)⟩
  obtain ⟨q,hq,hp,hs⟩ := Recovery.primitive_reduction x h0 hx
  have hn3 : ¬ ((3 : ℤ) ∣ q.x ∧ (3 : ℤ) ∣ q.y ∧ (3 : ℤ) ∣ q.z ∧ (3 : ℤ) ∣ q.w) := by
    intro hd
    have H := Quadruple.dvd_content_iff.mpr hd
    rw [hp] at H
    norm_num at H
  rcases Recovery.exists_good_order q hs hn3 with ho | ho | ho
  · obtain ⟨P,hP⟩ := Recovery.good_order_preimage q hp hs ho x.content
    exact ⟨P, Or.inl (hP.trans hq)⟩
  · have hpr : q.rotate.content = 1 := q.content_rotate.trans hp
    have hsr : q.rotate.cubeSum = 0 := q.cubeSum_rotate.trans hs
    obtain ⟨P,hP⟩ := Recovery.good_order_preimage q.rotate hpr hsr ho x.content
    refine ⟨P,Or.inr (Or.inr ?_)⟩
    rw [hP, Quadruple.scale_rotate, hq]
    exact x.rotate_three
  · have hpr : q.rotate.rotate.content = 1 :=
      q.rotate.content_rotate.trans (q.content_rotate.trans hp)
    have hsr : q.rotate.rotate.cubeSum = 0 :=
      q.rotate.cubeSum_rotate.trans (q.cubeSum_rotate.trans hs)
    obtain ⟨P,hP⟩ := Recovery.good_order_preimage q.rotate.rotate hpr hsr ho x.content
    refine ⟨P,Or.inr (Or.inl ?_)⟩
    rw [hP,Quadruple.scale_rotate,Quadruple.scale_rotate,hq]
    exact x.rotate_three
