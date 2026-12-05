-- Prove2me | solution 1 for RomanivSagan2026.sylvester_comm
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T02:18:48.637461+00:00
-- url     : https://prove2.me/submissions/d3462aa2-f81c-4a92-a1fa-da2805880607

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026.Lib

section Core

variable {R : Type*} [Ring R]

theorem group_inverse_main (r : R) : IsStronglyRegular r ↔ ∃ s : R, IsGroupInverse r s := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hyr : y * r = r * x := by
      calc y * r = y * (r * r * x) := by rw [hx]
        _ = y * (r * r) * x := by simp only [mul_assoc]
        _ = r * x := by rw [hy]
    -- a := r * x = y * r
    have hra : r * (r * x) = r := by rw [← mul_assoc, hx]
    have har : r * x * r = r := by rw [← hyr, mul_assoc, hy]
    have haa : r * x * (r * x) = r * x := by rw [← mul_assoc, har]
    have hs1 : y * r * x = y * (r * x) := mul_assoc y r x
    have hs2 : y * r * x = r * x * x := by rw [hyr]
    have hrs : r * (y * r * x) = r * x := by rw [hs2, ← mul_assoc, hra]
    have hsr : y * r * x * r = r * x := by rw [hs1, mul_assoc, har, hyr]
    refine ⟨y * r * x, ?_, ?_, ?_⟩
    · rw [mul_assoc, hrs, hra]
    · rw [hrs, hsr]
    · rw [hsr, hs2, ← mul_assoc, haa]
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨⟨s, h1⟩, s, ?_⟩
    calc s * (r * r) = s * r * r := by rw [mul_assoc]
      _ = r * s * r := by rw [h2]
      _ = r * (s * r) := by rw [mul_assoc]
      _ = r * (r * s) := by rw [h2]
      _ = r := by rw [← mul_assoc, h1]


/-- The group inverse lies in the double commutant. -/
theorem ginv_comm {r s y : R} (h : IsGroupInverse r s) (hy : y * r = r * y) :
    s * y = y * s := by
  obtain ⟨h1, h2, h3⟩ := h
  have hss : s * s * r = s := by rw [mul_assoc, ← h2, ← mul_assoc, h3]
  have hss' : r * s * s = s := by rw [h2, h3]
  have hr1 : r * (1 - r * s) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, h1, sub_self]
  have hre : r * s * r = r := by rw [mul_assoc, ← h2, ← mul_assoc, h1]
  have hr2 : (1 - r * s) * r = 0 := by rw [sub_mul, one_mul, hre, sub_self]
  have e1 : s * y = s * y * (r * s) := by
    have : s * y * (1 - r * s) = 0 := by
      calc s * y * (1 - r * s) = s * s * r * y * (1 - r * s) := by rw [hss]
        _ = s * s * (r * y) * (1 - r * s) := by simp only [mul_assoc]
        _ = s * s * (y * (r * (1 - r * s))) := by rw [← hy]; simp only [mul_assoc]
        _ = 0 := by rw [hr1, mul_zero, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this
  have e2 : y * s = r * s * y * s := by
    have : (1 - r * s) * y * s = 0 := by
      calc (1 - r * s) * y * s = (1 - r * s) * y * (r * s * s) := by rw [hss']
        _ = (1 - r * s) * (y * r) * s * s := by simp only [mul_assoc]
        _ = (1 - r * s) * r * y * s * s := by rw [hy]; simp only [mul_assoc]
        _ = 0 := by rw [hr2]; simp
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at this
    exact this
  calc s * y = s * y * (r * s) := e1
    _ = s * (y * r) * s := by simp only [mul_assoc]
    _ = s * (r * y) * s := by rw [hy]
    _ = s * r * y * s := by simp only [mul_assoc]
    _ = r * s * y * s := by rw [h2]
    _ = y * s := e2.symm

theorem ureg_char_main (r : R) :
    IsUnitRegular r ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ r = e * u := by
  constructor
  · rintro ⟨v, ⟨V, rfl⟩, hv⟩
    refine ⟨r * V, ↑V⁻¹, ?_, Units.isUnit _, ?_⟩
    · change r * ↑V * (r * ↑V) = r * ↑V
      rw [← mul_assoc, hv]
    · rw [mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨e, u, he, ⟨U, rfl⟩, rfl⟩
    refine ⟨↑U⁻¹, Units.isUnit _, ?_⟩
    calc e * ↑U * ↑U⁻¹ * (e * ↑U) = e * (↑U * ↑U⁻¹) * (e * ↑U) := by simp only [mul_assoc]
      _ = e * ↑U := by rw [Units.mul_inv, mul_one, ← mul_assoc, he.eq]

/-- The construction of Theorem 1: from a group inverse, `e = r s`, `u = r + (1 - e)`. -/
theorem ginv_decomp {r s : R} (h : IsGroupInverse r s) :
    IsIdempotentElem (r * s) ∧ IsUnit (r + (1 - r * s)) ∧
      r * s * (r + (1 - r * s)) = (r + (1 - r * s)) * (r * s) ∧
      r = r * s * (r + (1 - r * s)) := by
  have h' := h
  obtain ⟨h1, h2, h3⟩ := h
  have hidem : r * s * (r * s) = r * s := by
    rw [mul_assoc, ← mul_assoc s r s, h3]
  have hre : r * s * r = r := by rw [mul_assoc, ← h2, ← mul_assoc, h1]
  have hrr : r * (r * s) = r := by rw [← mul_assoc, h1]
  have hse : s * (r * s) = s := by rw [← mul_assoc, h3]
  have hes : r * s * s = s := by rw [h2, h3]
  have key1 : (r + (1 - r * s)) * (s + (1 - r * s)) = 1 := by
    have : (r + (1 - r * s)) * (s + (1 - r * s))
        = r * s + (r - r * (r * s)) + (s - r * s * s) + (1 - r * s - r * s + r * s * (r * s)) := by
      noncomm_ring
    rw [this, hrr, hes, hidem]; abel
  have key2 : (s + (1 - r * s)) * (r + (1 - r * s)) = 1 := by
    have : (s + (1 - r * s)) * (r + (1 - r * s))
        = s * r + (s - s * (r * s)) + (r - r * s * r) + (1 - r * s - r * s + r * s * (r * s)) := by
      noncomm_ring
    rw [this, hse, hre, hidem, ← h2]; abel
  refine ⟨hidem, ⟨⟨_, _, key1, key2⟩, rfl⟩, ?_, ?_⟩
  · have a1 : r * s * (r + (1 - r * s)) = r * s * r + (r * s - r * s * (r * s)) := by noncomm_ring
    have a2 : (r + (1 - r * s)) * (r * s) = r * (r * s) + (r * s - r * s * (r * s)) := by
      noncomm_ring
    rw [a1, a2, hre, hrr]
  · have a1 : r * s * (r + (1 - r * s)) = r * s * r + (r * s - r * s * (r * s)) := by noncomm_ring
    rw [a1, hre, hidem, sub_self, add_zero]

theorem sreg_char_main (r : R) :
    IsStronglyRegular r ↔
      ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ e * u = u * e ∧ r = e * u := by
  constructor
  · intro hr
    obtain ⟨s, hs⟩ := (group_inverse_main r).1 hr
    obtain ⟨a, b, c, d⟩ := ginv_decomp hs
    exact ⟨_, _, a, b, c, d⟩
  · rintro ⟨e, u, he, ⟨U, rfl⟩, hc, rfl⟩
    have hc' : e * ↑U⁻¹ = ↑U⁻¹ * e := by
      have := (Commute.units_inv_right (a := e) (u := U) hc)
      exact this
    have hsq : e * ↑U * (e * ↑U) = e * (↑U * ↑U) := by
      calc e * ↑U * (e * ↑U) = e * (↑U * e) * ↑U := by simp only [mul_assoc]
        _ = e * (e * ↑U) * ↑U := by rw [← hc]
        _ = e * (↑U * ↑U) := by rw [← mul_assoc e e, he.eq, mul_assoc]
    refine ⟨⟨↑U⁻¹, ?_⟩, ↑U⁻¹, ?_⟩
    · rw [hsq, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    · rw [hsq, ← mul_assoc, ← hc', mul_assoc, ← mul_assoc (↑U⁻¹ : R) (↑U) (↑U), Units.inv_mul,
        one_mul]


theorem sclear_12 (a : R) : IsSClearSR a ↔ ∃ e u v : R, IsIdempotentElem e ∧ IsUnit u ∧ IsUnit v ∧
      e * u = u * e ∧ e * v = v * e ∧ u * v = v * u ∧ a = e * u + v := by
  constructor
  · rintro ⟨r, v, hr, hv, rfl, hrv⟩
    obtain ⟨s, hs⟩ := (group_inverse_main r).1 hr
    have hsv : Commute s v := ginv_comm hs hrv.symm
    have hrv' : Commute r v := hrv
    obtain ⟨h1, h2, h3, h4⟩ := ginv_decomp hs
    have hev : Commute (r * s) v := hrv'.mul_left hsv
    refine ⟨r * s, r + (1 - r * s), v, h1, h2, hv, h3, hev,
      hrv'.add_left ((Commute.one_left v).sub_left hev), ?_⟩
    rw [← h4]
  · rintro ⟨e, u, v, he, hu, hv, heu, hev, huv, rfl⟩
    refine ⟨e * u, v, (sreg_char_main _).2 ⟨e, u, he, hu, heu, rfl⟩, hv, rfl, ?_⟩
    exact Commute.mul_left (a := e) (b := u) (c := v) hev huv

theorem sclear_23 (a : R) : (∃ e u v : R, IsIdempotentElem e ∧ IsUnit u ∧ IsUnit v ∧
      e * u = u * e ∧ e * v = v * e ∧ u * v = v * u ∧ a = e * u + v) ↔
    ∃ e w u' : R, IsIdempotentElem e ∧ IsUnit w ∧ IsUnit u' ∧
      e * w = w * e ∧ e * u' = u' * e ∧ w * u' = u' * w ∧ a = w * (e + u') := by
  constructor
  · rintro ⟨e, u, v, he, ⟨U, rfl⟩, hv, heu, hev, huv, rfl⟩
    have heU : Commute e (↑U : R) := heu
    have hUU : Commute (↑U : R) (↑U⁻¹ : R) := Commute.units_inv_right (Commute.refl _)
    refine ⟨e, U, (↑U⁻¹ : R) * v, he, U.isUnit, U⁻¹.isUnit.mul hv, heu,
      (Commute.units_inv_right heU).mul_right hev, hUU.mul_right huv, ?_⟩
    rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, heu]
  · rintro ⟨e, w, u', he, hw, hu', hew, heu', hwu', rfl⟩
    have hew' : Commute e w := hew
    refine ⟨e, w, w * u', he, hw, hw.mul hu', hew, hew'.mul_right heu',
      (Commute.refl w).mul_right hwu', ?_⟩
    rw [mul_add, hew]

theorem sclear_equiv_main (a : R) :
    (IsSClearSR a ↔ ∃ e u v : R, IsIdempotentElem e ∧ IsUnit u ∧ IsUnit v ∧
      e * u = u * e ∧ e * v = v * e ∧ u * v = v * u ∧ a = e * u + v) ∧
    (IsSClearSR a ↔ ∃ e w u' : R, IsIdempotentElem e ∧ IsUnit w ∧ IsUnit u' ∧
      e * w = w * e ∧ e * u' = u' * e ∧ w * u' = u' * w ∧ a = w * (e + u')) :=
  ⟨sclear_12 a, (sclear_12 a).trans (sclear_23 a)⟩

theorem sreg_of_idem {e : R} (he : IsIdempotentElem e) : IsStronglyRegular e :=
  ⟨⟨e, by rw [he.eq, he.eq]⟩, e, by rw [he.eq, he.eq]⟩

theorem sreg_of_unit {u : R} (hu : IsUnit u) : IsStronglyRegular u := by
  obtain ⟨U, rfl⟩ := hu
  refine ⟨⟨↑U⁻¹, ?_⟩, ↑U⁻¹, ?_⟩
  · rw [mul_assoc, Units.mul_inv, mul_one]
  · rw [← mul_assoc, Units.inv_mul, one_mul]

theorem ureg_of_sreg {r : R} (hr : IsStronglyRegular r) : IsUnitRegular r := by
  obtain ⟨e, u, he, hu, -, h⟩ := (sreg_char_main r).1 hr
  exact (ureg_char_main r).2 ⟨e, u, he, hu, h⟩

theorem hierarchy_main (a : R) :
    (IsStronglyClean a → IsSClearSR a) ∧ (IsStrongly2Good a → IsSClearSR a) ∧
    (IsSClearSR a → IsSClearUR a) ∧ (IsSClearUR a → IsClear a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨e, v, he, hv, h, hc⟩
    exact ⟨e, v, sreg_of_idem he, hv, h, hc⟩
  · rintro ⟨u, v, hu, hv, h, hc⟩
    exact ⟨u, v, sreg_of_unit hu, hv, h, hc⟩
  · rintro ⟨r, v, hr, hv, h, hc⟩
    exact ⟨r, v, ureg_of_sreg hr, hv, h, hc⟩
  · rintro ⟨r, v, hr, hv, h, -⟩
    exact ⟨r, v, hr, hv, h⟩

theorem abelian_main (hR : IsAbelianRing R) :
    (∀ r : R, IsUnitRegular r ↔ IsStronglyRegular r) ∧
    ∀ a : R, IsSClearUR a ↔ IsSClearSR a := by
  have key : ∀ r : R, IsUnitRegular r ↔ IsStronglyRegular r := by
    intro r
    refine ⟨fun h => ?_, ureg_of_sreg⟩
    obtain ⟨e, u, he, hu, h⟩ := (ureg_char_main r).1 h
    exact (sreg_char_main r).2 ⟨e, u, he, hu, hR e he u, h⟩
  refine ⟨key, fun a => ⟨?_, (hierarchy_main a).2.2.1⟩⟩
  rintro ⟨r, v, hr, hv, h, hc⟩
  exact ⟨r, v, (key r).1 hr, hv, h, hc⟩

end Core

section Transfer

theorem hom_image_main {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    ((∀ a : R, IsSClearUR a) → ∀ b : S, IsSClearUR b) ∧
    ((∀ a : R, IsSClearSR a) → ∀ b : S, IsSClearSR b) := by
  refine ⟨fun h b => ?_, fun h b => ?_⟩
  · obtain ⟨a, rfl⟩ := hf b
    obtain ⟨r, u, ⟨v, hv, hrv⟩, hu, rfl, hc⟩ := h a
    exact ⟨f r, f u, ⟨f v, hv.map f, by rw [← map_mul, ← map_mul, hrv]⟩, hu.map f, map_add f r u,
      by rw [← map_mul, hc, map_mul]⟩
  · obtain ⟨a, rfl⟩ := hf b
    obtain ⟨r, u, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hu, rfl, hc⟩ := h a
    exact ⟨f r, f u, ⟨⟨f x, by rw [← map_mul, ← map_mul, hx]⟩, f y,
      by rw [← map_mul, ← map_mul, hy]⟩, hu.map f, map_add f r u, by rw [← map_mul, hc, map_mul]⟩

theorem pi_closed_main {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] :
    ((∀ i, ∀ a : R i, IsSClearUR a) → ∀ a : (∀ i, R i), IsSClearUR a) ∧
    ((∀ i, ∀ a : R i, IsSClearSR a) → ∀ a : (∀ i, R i), IsSClearSR a) := by
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · choose r u hr hu ha hc using fun i => h i (a i)
    choose v hv hrv using fun i => hr i
    exact ⟨r, u, ⟨v, Pi.isUnit_iff.2 hv, funext fun i => hrv i⟩, Pi.isUnit_iff.2 hu,
      funext fun i => ha i, funext fun i => hc i⟩
  · choose r u hr hu ha hc using fun i => h i (a i)
    choose x hx using fun i => (hr i).1
    choose y hy using fun i => (hr i).2
    exact ⟨r, u, ⟨⟨x, funext fun i => hx i⟩, y, funext fun i => hy i⟩, Pi.isUnit_iff.2 hu,
      funext fun i => ha i, funext fun i => hc i⟩

theorem clear_int_main (a : ℤ) : IsClear a ↔ -2 ≤ a ∧ a ≤ 2 := by
  constructor
  · rintro ⟨r, u, ⟨v, hv, hrv⟩, hu, rfl⟩
    have hr : r = 0 ∨ r = 1 ∨ r = -1 := by
      rcases Int.isUnit_iff.1 hv with rfl | rfl
      · have : r * (r - 1) = 0 := by linarith [hrv]
        rcases mul_eq_zero.1 this with h | h <;> omega
      · have : r * (r + 1) = 0 := by linarith [hrv]
        rcases mul_eq_zero.1 this with h | h <;> omega
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> omega
  · rintro ⟨h1, h2⟩
    have hu1 : IsUnit (1 : ℤ) := isUnit_one
    have hum : IsUnit (-1 : ℤ) := isUnit_one.neg
    have r0 : IsUnitRegular (0 : ℤ) := ⟨1, hu1, by norm_num⟩
    have r1 : IsUnitRegular (1 : ℤ) := ⟨1, hu1, by norm_num⟩
    have rm : IsUnitRegular (-1 : ℤ) := ⟨-1, hum, by norm_num⟩
    interval_cases a
    · exact ⟨-1, -1, rm, hum, by norm_num⟩
    · exact ⟨0, -1, r0, hum, by norm_num⟩
    · exact ⟨1, -1, r1, hum, by norm_num⟩
    · exact ⟨0, 1, r0, hu1, by norm_num⟩
    · exact ⟨1, 1, r1, hu1, by norm_num⟩

end Transfer

section Pierce

theorem pierce_main {R : Type*} [CommRing R] (a : R) :
    (IsClear a ↔ IsSClearSR a) ∧
    (IsClear a ↔ ∃ e : R, IsIdempotentElem e ∧
      (∃ x y s t : R, a * e = x + y ∧ x * e = x ∧ y * e = y ∧ x * s = e ∧ y * t = e) ∧
      ∃ w : R, a * (1 - e) * w = 1 - e) ∧
    ((∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
      (IsClear a ↔ IsUnit a ∨ IsTwoGood a)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, u, hr, hu, h⟩
    have habel : IsAbelianRing R := fun e _ x => mul_comm e x
    exact ((abelian_main habel).2 a).1 ⟨r, u, hr, hu, h, mul_comm r u⟩
  · intro h
    exact (hierarchy_main a).2.2.2 ((hierarchy_main a).2.2.1 h)
  · rintro ⟨r, u, hr, ⟨U, rfl⟩, rfl⟩
    obtain ⟨e, v, he, ⟨V, rfl⟩, rfl⟩ := (ureg_char_main r).1 hr
    have hU := U.mul_inv
    have hV := V.mul_inv
    have he' : e * e = e := he.eq
    refine ⟨e, he, ⟨e * V, U * e, ↑V⁻¹, ↑U⁻¹, by linear_combination (V : R) * he', ?_, ?_, ?_, ?_⟩, ↑U⁻¹, ?_⟩
    · linear_combination (V : R) * he'
    · linear_combination (U : R) * he'
    · linear_combination e * hV
    · linear_combination e * hU
    · linear_combination (-(V : R) * ↑U⁻¹) * he' + (1 - e) * hU
  · rintro ⟨e, he, ⟨x, y, s, t, hxy, hx, hy, hxs, hyt⟩, w, hw⟩
    have he' : e * e = e := he.eq
    have hv1 : (x + (1 - e)) * (s * e + (1 - e)) = 1 := by
      linear_combination e * hxs - hx - s * he' + 2 * he'
    have hu1 : (y + a * (1 - e)) * (t * e + w * (1 - e)) = 1 := by
      linear_combination e * hyt - w * hy - a * t * he' + (1 - e) * hw + 2 * he'
    refine ⟨x, y + a * (1 - e), (ureg_char_main x).2 ⟨e, x + (1 - e), he,
      ⟨⟨x + (1 - e), s * e + (1 - e), hv1, by rw [mul_comm]; exact hv1⟩, rfl⟩, ?_⟩,
      ⟨⟨y + a * (1 - e), t * e + w * (1 - e), hu1, by rw [mul_comm]; exact hu1⟩, rfl⟩, ?_⟩
    · linear_combination -hx + he'
    · linear_combination hxy
  · intro hc
    constructor
    · rintro ⟨r, u, hr, hu, rfl⟩
      obtain ⟨e, v, he, hv, rfl⟩ := (ureg_char_main r).1 hr
      rcases hc e he with rfl | rfl
      · left
        simpa using hu
      · right
        exact ⟨1 * v, u, by simpa using hv, hu, rfl⟩
    · rintro (h | ⟨u, v, hu, hv, rfl⟩)
      · exact ⟨0, a, ⟨1, isUnit_one, by simp⟩, h, by simp⟩
      · exact ⟨u, v, ureg_of_sreg (sreg_of_unit hu), hv, rfl⟩

end Pierce

section T2lib

variable {R : Type*} [Ring R]

theorem t2_ext {a b d a' b' d' : R} :
    (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) = !![a', b'; 0, d'] ↔
      a = a' ∧ b = b' ∧ d = d' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrFun (congrFun h 0) 0
    · simpa using congrFun (congrFun h 0) 1
    · simpa using congrFun (congrFun h 1) 1
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem t2_mul (a b d a' b' d' : R) :
    (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) * !![a', b'; 0, d'] =
      !![a * a', a * b' + b * d'; 0, d * d'] := by
  simp

theorem t2_add (a b d a' b' d' : R) :
    (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) + !![a', b'; 0, d'] =
      !![a + a', b + b'; 0, d + d'] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isUpper_t2 (a b d : R) : IsUpper (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) := by
  simp [IsUpper]

theorem upper_eq {A : Matrix (Fin 2) (Fin 2) R} (hA : IsUpper A) :
    A = !![A 0 0, A 0 1; 0, A 1 1] := by
  rw [← hA]
  exact Matrix.eta_fin_two A

theorem exists_t2 {A : Matrix (Fin 2) (Fin 2) R} (hA : IsUpper A) :
    ∃ a b d : R, A = !![a, b; 0, d] :=
  ⟨_, _, _, upper_eq hA⟩

theorem unitT2_iff (a b d : R) :
    IsUnitT2 (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) ↔ IsUnit a ∧ IsUnit d := by
  constructor
  · rintro ⟨-, B, hB, h1, h2⟩
    obtain ⟨p, q, r, rfl⟩ := exists_t2 hB
    rw [t2_mul, Matrix.one_fin_two, t2_ext] at h1 h2
    exact ⟨⟨⟨a, p, h1.1, h2.1⟩, rfl⟩, ⟨⟨d, r, h1.2.2, h2.2.2⟩, rfl⟩⟩
  · rintro ⟨⟨A', rfl⟩, ⟨D, rfl⟩⟩
    refine ⟨isUpper_t2 _ _ _, !![↑A'⁻¹, -(↑A'⁻¹ * b * ↑D⁻¹); 0, ↑D⁻¹], isUpper_t2 _ _ _, ?_, ?_⟩
    · rw [t2_mul, Matrix.one_fin_two, t2_ext]
      refine ⟨A'.mul_inv, ?_, D.mul_inv⟩
      rw [mul_neg, ← mul_assoc, ← mul_assoc, A'.mul_inv, one_mul, neg_add_cancel]
    · rw [t2_mul, Matrix.one_fin_two, t2_ext]
      refine ⟨A'.inv_mul, ?_, D.inv_mul⟩
      rw [neg_mul, mul_assoc (↑A'⁻¹ * b), D.inv_mul, mul_one, add_neg_cancel]

theorem t2_ureg_abd (a b d : R) :
    IsUnitRegularT2 (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) ↔
      IsUnitRegular a ∧ IsUnitRegular d ∧ ∃ s t : R, b = a * s + t * d := by
  constructor
  · rintro ⟨-, V, hVu, hV⟩
    obtain ⟨v1, w, v2, rfl⟩ := exists_t2 hVu.1
    obtain ⟨hv1, hv2⟩ := (unitT2_iff v1 w v2).1 hVu
    rw [t2_mul, t2_mul, t2_ext] at hV
    obtain ⟨h1, h2, h3⟩ := hV
    refine ⟨⟨v1, hv1, h1⟩, ⟨v2, hv2, h3⟩, v1 * b + w * d, b * v2, ?_⟩
    calc b = a * v1 * b + (a * w + b * v2) * d := h2.symm
      _ = a * (v1 * b + w * d) + b * v2 * d := by noncomm_ring
  · rintro ⟨⟨v1, hv1, h1⟩, ⟨v2, hv2, h3⟩, s, t, rfl⟩
    refine ⟨isUpper_t2 _ _ _, !![v1, -(v1 * t + s * v2); 0, v2],
      (unitT2_iff _ _ _).2 ⟨hv1, hv2⟩, ?_⟩
    rw [t2_mul, t2_mul, t2_ext]
    refine ⟨h1, ?_, h3⟩
    have e : a * v1 * (a * s + t * d) + (a * -(v1 * t + s * v2) + (a * s + t * d) * v2) * d
        = a * v1 * a * s + t * (d * v2 * d) := by noncomm_ring
    rw [e, h1, h3]

end T2lib

section T2main

theorem t2_ureg_main {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsUnitRegularT2 A ↔ IsUnitRegular (A 0 0) ∧ IsUnitRegular (A 1 1) ∧
      ∃ s t : R, A 0 1 = A 0 0 * s + t * A 1 1 := by
  obtain ⟨a, b, d, rfl⟩ := exists_t2 hA
  exact t2_ureg_abd a b d

theorem ycond_comm {R : Type*} [CommRing R] {e1 e2 : R} (V1 V2 : Rˣ)
    (he1 : IsIdempotentElem e1) (he2 : IsIdempotentElem e2) (y : R) :
    (∃ s t : R, y = e1 * V1 * s + t * (e2 * V2)) ↔ (1 - e1) * y * (1 - e2) = 0 := by
  have h1 : e1 * e1 = e1 := he1.eq
  have h2 : e2 * e2 = e2 := he2.eq
  have hV1 := V1.mul_inv
  have hV2 := V2.mul_inv
  constructor
  · rintro ⟨s, t, rfl⟩
    linear_combination (-((V1 : R) * s * (1 - e2))) * h1 + (-(t * (V2 : R) * (1 - e1))) * h2
  · intro h
    refine ⟨↑V1⁻¹ * y, (1 - e1) * y * ↑V2⁻¹, ?_⟩
    linear_combination h - e1 * y * hV1 - (1 - e1) * y * e2 * hV2

theorem t2_ureg_comm {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsUnitRegularT2 A ↔ ∃ e₁ e₂ v₁ v₂ : R, IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
      IsUnit v₁ ∧ IsUnit v₂ ∧ A 0 0 = e₁ * v₁ ∧ A 1 1 = e₂ * v₂ ∧
      (1 - e₁) * A 0 1 * (1 - e₂) = 0 := by
  rw [t2_ureg_main A hA]
  constructor
  · rintro ⟨h1, h2, s, t, hb⟩
    obtain ⟨e1, v1, he1, ⟨V1, rfl⟩, ha⟩ := (ureg_char_main _).1 h1
    obtain ⟨e2, v2, he2, ⟨V2, rfl⟩, hd⟩ := (ureg_char_main _).1 h2
    refine ⟨e1, e2, V1, V2, he1, he2, V1.isUnit, V2.isUnit, ha, hd, ?_⟩
    rw [← ycond_comm V1 V2 he1 he2]
    exact ⟨s, t, by rw [hb, ha, hd]⟩
  · rintro ⟨e1, e2, v1, v2, he1, he2, ⟨V1, rfl⟩, ⟨V2, rfl⟩, ha, hd, hy⟩
    obtain ⟨s, t, hst⟩ := (ycond_comm V1 V2 he1 he2 _).2 hy
    exact ⟨(ureg_char_main _).2 ⟨e1, V1, he1, V1.isUnit, ha⟩,
      (ureg_char_main _).2 ⟨e2, V2, he2, V2.isUnit, hd⟩, s, t, by rw [hst, ha, hd]⟩

theorem ureg_connected {R : Type*} [Ring R] (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (r : R) : IsUnitRegular r ↔ r = 0 ∨ IsUnit r := by
  constructor
  · intro h
    obtain ⟨e, v, he, hv, rfl⟩ := (ureg_char_main r).1 h
    rcases hc e he with rfl | rfl
    · left
      simp
    · right
      simpa using hv
  · rintro (rfl | h)
    · exact ⟨1, isUnit_one, by simp⟩
    · exact ureg_of_sreg (sreg_of_unit h)

theorem t2_connected {R : Type*} [Ring R] (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsUnitRegularT2 A ↔ IsStronglyRegularT2 A := by
  obtain ⟨a, b, d, rfl⟩ := exists_t2 hA
  rw [t2_ureg_abd]
  constructor
  · rintro ⟨ha, hd, s, t, hb⟩
    rw [ureg_connected hc] at ha hd
    rcases ha with rfl | ⟨A', rfl⟩ <;> rcases hd with rfl | ⟨D, rfl⟩
    · have hb0 : b = 0 := by simpa using hb
      subst hb0
      refine ⟨isUpper_t2 _ _ _, ⟨!![0, 0; 0, 0], isUpper_t2 _ _ _, ?_⟩,
        !![0, 0; 0, 0], isUpper_t2 _ _ _, ?_⟩ <;>
      · rw [t2_mul, t2_mul, t2_ext]
        simp
    · refine ⟨isUpper_t2 _ _ _, ⟨!![0, 0; 0, ↑D⁻¹], isUpper_t2 _ _ _, ?_⟩,
        !![0, b * ↑D⁻¹ * ↑D⁻¹; 0, ↑D⁻¹], isUpper_t2 _ _ _, ?_⟩
      · rw [t2_mul, t2_mul, t2_ext]
        refine ⟨by simp, ?_, ?_⟩
        · simp [mul_assoc]
        · rw [mul_assoc, Units.mul_inv, mul_one]
      · rw [t2_mul, t2_mul, t2_ext]
        refine ⟨by simp, ?_, ?_⟩
        · simp only [zero_mul, zero_add]
          rw [mul_assoc, ← mul_assoc (↑D⁻¹ : R), Units.inv_mul, one_mul, mul_assoc,
            Units.inv_mul, mul_one]
        · rw [← mul_assoc, Units.inv_mul, one_mul]
    · refine ⟨isUpper_t2 _ _ _, ⟨!![↑A'⁻¹, ↑A'⁻¹ * ↑A'⁻¹ * b; 0, 0], isUpper_t2 _ _ _, ?_⟩,
        !![↑A'⁻¹, 0; 0, 0], isUpper_t2 _ _ _, ?_⟩
      · rw [t2_mul, t2_mul, t2_ext]
        refine ⟨?_, ?_, by simp⟩
        · rw [mul_assoc, Units.mul_inv, mul_one]
        · simp only [mul_zero, add_zero]
          simp [mul_assoc]
      · rw [t2_mul, t2_mul, t2_ext]
        refine ⟨?_, ?_, by simp⟩
        · rw [← mul_assoc, Units.inv_mul, one_mul]
        · simp only [mul_zero, add_zero]
          rw [← mul_assoc, Units.inv_mul, one_mul]
    · obtain ⟨-, B, hB, h1, h2⟩ := (unitT2_iff (↑A' : R) b ↑D).2 ⟨A'.isUnit, D.isUnit⟩
      refine ⟨isUpper_t2 _ _ _, ⟨B, hB, ?_⟩, B, hB, ?_⟩
      · rw [mul_assoc, h1, mul_one]
      · rw [← mul_assoc, h2, one_mul]
  · rintro ⟨-, ⟨X, hX, hAX⟩, ⟨Y, hY, hYA⟩⟩
    obtain ⟨x1, x2, x3, rfl⟩ := exists_t2 hX
    obtain ⟨y1, y2, y3, rfl⟩ := exists_t2 hY
    rw [t2_mul, t2_mul, t2_ext] at hAX hYA
    have ha : IsUnitRegular a := ureg_of_sreg ⟨⟨x1, hAX.1⟩, y1, hYA.1⟩
    have hd : IsUnitRegular d := ureg_of_sreg ⟨⟨x3, hAX.2.2⟩, y3, hYA.2.2⟩
    refine ⟨ha, hd, ?_⟩
    rcases (ureg_connected hc a).1 ha with rfl | ⟨A', rfl⟩
    · rcases (ureg_connected hc d).1 hd with rfl | ⟨D, rfl⟩
      · have hb0 : b = 0 := by simpa using hAX.2.1.symm
        exact ⟨0, 0, by simp [hb0]⟩
      · refine ⟨0, b * ↑D⁻¹, ?_⟩
        rw [mul_assoc, Units.inv_mul, mul_one, zero_mul, zero_add]
    · refine ⟨↑A'⁻¹ * b, 0, ?_⟩
      rw [← mul_assoc, Units.mul_inv, one_mul, zero_mul, add_zero]

end T2main

section Sylvester

theorem sylvester_abd {R : Type*} [Ring R] (a b d : R) :
    IsSClearURT2 (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) R) ↔
      ∃ r₁ u₁ r₂ u₂ y s t : R, IsUnitRegular r₁ ∧ IsUnitRegular r₂ ∧ IsUnit u₁ ∧ IsUnit u₂ ∧
        a = r₁ + u₁ ∧ d = r₂ + u₂ ∧ r₁ * u₁ = u₁ * r₁ ∧ r₂ * u₂ = u₂ * r₂ ∧
        y = r₁ * s + t * r₂ ∧ a * y - y * d = r₁ * b - b * r₂ := by
  constructor
  · rintro ⟨R0, U, hR0, hU, hsum, hcomm⟩
    obtain ⟨r1, y, r2, rfl⟩ := exists_t2 hR0.1
    obtain ⟨u1, z, u2, rfl⟩ := exists_t2 hU.1
    obtain ⟨hr1, hr2, s, t, hy⟩ := (t2_ureg_abd _ _ _).1 hR0
    obtain ⟨hu1, hu2⟩ := (unitT2_iff _ _ _).1 hU
    rw [t2_add, t2_ext] at hsum
    rw [t2_mul, t2_mul, t2_ext] at hcomm
    obtain ⟨rfl, rfl, rfl⟩ := hsum
    obtain ⟨h1, h2, h3⟩ := hcomm
    refine ⟨r1, u1, r2, u2, y, s, t, hr1, hr2, hu1, hu2, rfl, rfl, h1, h3, hy, ?_⟩
    have key : (r1 + u1) * y - y * (r2 + u2) - (r1 * (y + z) - (y + z) * r2)
        = (u1 * y + z * r2) - (r1 * z + y * u2) := by noncomm_ring
    rw [h2, sub_self] at key
    exact sub_eq_zero.1 key
  · rintro ⟨r1, u1, r2, u2, y, s, t, hr1, hr2, hu1, hu2, rfl, rfl, h1, h3, hy, hsyl⟩
    refine ⟨!![r1, y; 0, r2], !![u1, b - y; 0, u2], (t2_ureg_abd _ _ _).2 ⟨hr1, hr2, s, t, hy⟩,
      (unitT2_iff _ _ _).2 ⟨hu1, hu2⟩, ?_, ?_⟩
    · rw [t2_add, t2_ext]
      exact ⟨rfl, by abel, rfl⟩
    · rw [t2_mul, t2_mul, t2_ext]
      refine ⟨h1, ?_, h3⟩
      have key : r1 * (b - y) + y * u2 - (u1 * y + (b - y) * r2)
          = (r1 * b - b * r2) - ((r1 + u1) * y - y * (r2 + u2)) := by noncomm_ring
      rw [hsyl, sub_self] at key
      exact sub_eq_zero.1 key

theorem sylvester_main {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsSClearURT2 A ↔
      ∃ r₁ u₁ r₂ u₂ y s t : R, IsUnitRegular r₁ ∧ IsUnitRegular r₂ ∧ IsUnit u₁ ∧ IsUnit u₂ ∧
        A 0 0 = r₁ + u₁ ∧ A 1 1 = r₂ + u₂ ∧ r₁ * u₁ = u₁ * r₁ ∧ r₂ * u₂ = u₂ * r₂ ∧
        y = r₁ * s + t * r₂ ∧ A 0 0 * y - y * A 1 1 = r₁ * A 0 1 - A 0 1 * r₂ := by
  obtain ⟨a, b, d, rfl⟩ := exists_t2 hA
  exact sylvester_abd a b d

theorem sylvester_comm {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hA : IsUpper A) :
    IsSClearURT2 A ↔ ∃ e₁ e₂ v₁ v₂ u₁ u₂ y : R,
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ IsUnit v₁ ∧ IsUnit v₂ ∧
      IsUnit u₁ ∧ IsUnit u₂ ∧
      A 0 0 = e₁ * v₁ + u₁ ∧ A 1 1 = e₂ * v₂ + u₂ ∧
      e₁ * v₁ * u₁ = u₁ * (e₁ * v₁) ∧ e₂ * v₂ * u₂ = u₂ * (e₂ * v₂) ∧
      (1 - e₁) * y * (1 - e₂) = 0 ∧
      A 0 0 * y - y * A 1 1 = e₁ * v₁ * A 0 1 - A 0 1 * (e₂ * v₂) := by
  rw [sylvester_main A hA]
  constructor
  · rintro ⟨r1, u1, r2, u2, y, s, t, hr1, hr2, hu1, hu2, ha, hd, h1, h3, hy, hsyl⟩
    obtain ⟨e1, v1, he1, ⟨V1, rfl⟩, rfl⟩ := (ureg_char_main _).1 hr1
    obtain ⟨e2, v2, he2, ⟨V2, rfl⟩, rfl⟩ := (ureg_char_main _).1 hr2
    exact ⟨e1, e2, V1, V2, u1, u2, y, he1, he2, V1.isUnit, V2.isUnit, hu1, hu2, ha, hd, h1, h3,
      (ycond_comm V1 V2 he1 he2 y).1 ⟨s, t, hy⟩, hsyl⟩
  · rintro ⟨e1, e2, v1, v2, u1, u2, y, he1, he2, ⟨V1, rfl⟩, ⟨V2, rfl⟩, hu1, hu2, ha, hd, h1, h3,
      hy, hsyl⟩
    obtain ⟨s, t, hst⟩ := (ycond_comm V1 V2 he1 he2 y).2 hy
    exact ⟨e1 * V1, u1, e2 * V2, u2, y, s, t, (ureg_char_main _).2 ⟨e1, V1, he1, V1.isUnit, rfl⟩,
      (ureg_char_main _).2 ⟨e2, V2, he2, V2.isUnit, rfl⟩, hu1, hu2, ha, hd, h1, h3, hst, hsyl⟩

end Sylvester

section T2Int

theorem idem_int {e : ℤ} (he : e * e = e) : e = 0 ∨ e = 1 := by
  have : e * (e - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> omega

theorem ureg_int {r : ℤ} (hr : IsUnitRegular r) : r = 0 ∨ r = 1 ∨ r = -1 := by
  obtain ⟨v, hv, hrv⟩ := hr
  rcases Int.isUnit_iff.1 hv with rfl | rfl
  · have : r * (r - 1) = 0 := by linarith [hrv]
    rcases mul_eq_zero.1 this with h | h <;> omega
  · have : r * (r + 1) = 0 := by linarith [hrv]
    rcases mul_eq_zero.1 this with h | h <;> omega

theorem ureg_int_zero : IsUnitRegular (0 : ℤ) := ⟨1, isUnit_one, by norm_num⟩

theorem ureg_int_neg_one : IsUnitRegular (-1 : ℤ) := ⟨-1, isUnit_one.neg, by norm_num⟩

theorem int_connected : ∀ e : ℤ, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  fun _ he => idem_int he.eq

theorem t2_int_part1 (b : ℤ) : IsSClearURT2 !![1, b; 0, -2] ↔ 3 ∣ b := by
  rw [sylvester_abd]
  constructor
  · rintro ⟨r1, u1, r2, u2, y, s, t, hr1, hr2, hu1, hu2, ha, hd, -, -, -, hsyl⟩
    rcases ureg_int hr1 with rfl | rfl | rfl <;> rcases ureg_int hr2 with rfl | rfl | rfl <;>
      rcases Int.isUnit_iff.1 hu1 with rfl | rfl <;> rcases Int.isUnit_iff.1 hu2 with rfl | rfl <;>
      omega
  · rintro ⟨k, rfl⟩
    exact ⟨0, 1, -1, -1, k, 0, -k, ureg_int_zero, ureg_int_neg_one, isUnit_one, isUnit_one.neg,
      by norm_num, by norm_num, by ring, by ring, by ring, by ring⟩

theorem t2_int_main :
    (∀ b : ℤ, IsSClearURT2 !![1, b; 0, -2] ↔ 3 ∣ b) ∧
    IsClearT2 !![(1 : ℤ), 1; 0, -2] ∧ ¬ IsSClearURT2 !![(1 : ℤ), 1; 0, -2] ∧
    IsSClearSRT2 !![(1 : ℤ), 3; 0, -2] ∧
    (¬ ∃ E U : Matrix (Fin 2) (Fin 2) ℤ, IsUpper E ∧ E * E = E ∧ IsUnitT2 U ∧
      !![(1 : ℤ), 3; 0, -2] = E + U) ∧
    (¬ ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnitT2 U ∧ IsUnitT2 V ∧
      !![(1 : ℤ), 3; 0, -2] = U + V) := by
  refine ⟨t2_int_part1, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨!![0, 0; 0, -1], !![1, 1; 0, -1],
      (t2_ureg_abd _ _ _).2 ⟨ureg_int_zero, ureg_int_neg_one, 0, 0, by norm_num⟩,
      (unitT2_iff _ _ _).2 ⟨isUnit_one, isUnit_one.neg⟩, ?_⟩
    rw [t2_add, t2_ext]
    norm_num
  · rw [t2_int_part1]
    norm_num
  · refine ⟨!![0, 1; 0, -1], !![1, 2; 0, -1],
      (t2_connected int_connected _ (isUpper_t2 _ _ _)).1
        ((t2_ureg_abd _ _ _).2 ⟨ureg_int_zero, ureg_int_neg_one, 0, -1, by norm_num⟩),
      (unitT2_iff _ _ _).2 ⟨isUnit_one, isUnit_one.neg⟩, ?_, ?_⟩
    · rw [t2_add, t2_ext]
      norm_num
    · rw [t2_mul, t2_mul, t2_ext]
      norm_num
  · rintro ⟨E, U, hE, hEE, hU, hsum⟩
    obtain ⟨e1, x, e2, rfl⟩ := exists_t2 hE
    obtain ⟨u1, z, u2, rfl⟩ := exists_t2 hU.1
    obtain ⟨-, hu2⟩ := (unitT2_iff _ _ _).1 hU
    rw [t2_mul, t2_ext] at hEE
    rw [t2_add, t2_ext] at hsum
    rcases idem_int hEE.2.2 with h | h <;> rcases Int.isUnit_iff.1 hu2 with h' | h' <;> omega
  · rintro ⟨U, V, hU, hV, hsum⟩
    obtain ⟨u1, z, u2, rfl⟩ := exists_t2 hU.1
    obtain ⟨v1, w, v2, rfl⟩ := exists_t2 hV.1
    obtain ⟨hu1, -⟩ := (unitT2_iff _ _ _).1 hU
    obtain ⟨hv1, -⟩ := (unitT2_iff _ _ _).1 hV
    rw [t2_add, t2_ext] at hsum
    rcases Int.isUnit_iff.1 hu1 with h | h <;> rcases Int.isUnit_iff.1 hv1 with h' | h' <;> omega

end T2Int

section Scalar

theorem s2g_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T) {a : S}
    (h : IsStrongly2Good a) : IsStrongly2Good (f a) := by
  obtain ⟨u, v, hu, hv, rfl, hc⟩ := h
  exact ⟨f u, f v, hu.map f, hv.map f, map_add f u v, by rw [← map_mul, hc, map_mul]⟩

variable {R : Type*} [CommRing R]

theorem s2g_blocks {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (c : R)
    (h1 : IsStrongly2Good (c • (1 : Matrix m m R)))
    (h2 : IsStrongly2Good (c • (1 : Matrix n n R))) :
    IsStrongly2Good (c • (1 : Matrix (m ⊕ n) (m ⊕ n) R)) := by
  obtain ⟨U1, V1, hU1, hV1, e1, hc1⟩ := h1
  obtain ⟨U2, V2, hU2, hV2, e2, hc2⟩ := h2
  refine ⟨Matrix.fromBlocks U1 0 0 U2, Matrix.fromBlocks V1 0 0 V2, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hU1).mul ((Matrix.isUnit_iff_isUnit_det _).1 hU2)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hV1).mul ((Matrix.isUnit_iff_isUnit_det _).1 hV2)
  · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero, e1, e2,
      Matrix.fromBlocks_add, add_zero, add_zero]
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hc1, hc2]

theorem s2g_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (c : R) (h : IsStrongly2Good (c • (1 : Matrix m m R))) :
    IsStrongly2Good (c • (1 : Matrix n n R)) := by
  have := s2g_map (Matrix.reindexAlgEquiv R R e).toRingHom h
  convert this using 1
  simp [Matrix.submatrix_smul, Matrix.submatrix_one_equiv]

theorem s2g_two (c : R) : IsStrongly2Good (c • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  refine ⟨!![c, 1; -1, 0], !![0, -1; 1, c], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem s2g_three (c : R) : IsStrongly2Good (c • (1 : Matrix (Fin 3) (Fin 3) R)) := by
  refine ⟨!![c, 1, 0; 0, c, 1; -1, 0, 0], !![0, -1, 0; 0, 0, -1; 1, 0, c], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    simp
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem scalar_s2g (c : R) : ∀ n : ℕ, 2 ≤ n →
    IsStrongly2Good (c • (1 : Matrix (Fin n) (Fin n) R)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
    · exact s2g_two c
    · exact s2g_three c
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact s2g_reindex finSumFinEquiv c (s2g_blocks c (ih m (by omega) (by omega)) (s2g_two c))

theorem scalar_main (c : R) (n : ℕ) (hn : 2 ≤ n) :
    IsStrongly2Good (c • (1 : Matrix (Fin n) (Fin n) R)) ∧
    IsSClearSR (c • (1 : Matrix (Fin n) (Fin n) R)) :=
  ⟨scalar_s2g c n hn, (hierarchy_main _).2.1 (scalar_s2g c n hn)⟩

end Scalar

section Diagonal

theorem sclearUR_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T) {a : S}
    (h : IsSClearUR a) : IsSClearUR (f a) := by
  obtain ⟨r, u, ⟨v, hv, hrv⟩, hu, rfl, hc⟩ := h
  exact ⟨f r, f u, ⟨f v, hv.map f, by rw [← map_mul, ← map_mul, hrv]⟩, hu.map f, map_add f r u,
    by rw [← map_mul, hc, map_mul]⟩

theorem sclearSR_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T) {a : S}
    (h : IsSClearSR a) : IsSClearSR (f a) := by
  obtain ⟨r, u, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hu, rfl, hc⟩ := h
  exact ⟨f r, f u, ⟨⟨f x, by rw [← map_mul, ← map_mul, hx]⟩, f y,
    by rw [← map_mul, ← map_mul, hy]⟩, hu.map f, map_add f r u, by rw [← map_mul, hc, map_mul]⟩

variable {R : Type*} [CommRing R]

/-- Conjugation `M ↦ P M Q` by mutually inverse matrices, as a ring hom. -/
def conjHom {n : ℕ} (P Q : Matrix (Fin n) (Fin n) R) (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) R where
  toFun M := P * M * Q
  map_one' := by rw [mul_one, hPQ]
  map_mul' M N := by
    calc P * (M * N) * Q = P * M * (Q * P) * N * Q := by rw [hQP, mul_one]; simp only [mul_assoc]
      _ = P * M * Q * (P * N * Q) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]

theorem diag_of_comm [IsDomain R] {n : ℕ} {d : Fin n → R} (hd : Function.Injective d)
    {M : Matrix (Fin n) (Fin n) R} (h : M * Matrix.diagonal d = Matrix.diagonal d * M) :
    M = Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    have e := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    have : (d i - d j) * M i j = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (hd (sub_eq_zero.1 h0)) hij
    · exact h0

theorem diag_sclearUR_imp [IsDomain R] {n : ℕ} {d : Fin n → R} (hd : Function.Injective d)
    (h : IsSClearUR (Matrix.diagonal d)) : ∀ i, IsUnit (d i) ∨ IsTwoGood (d i) := by
  obtain ⟨R0, U, ⟨W, hW, hRW⟩, hU, hsum, hc⟩ := h
  have hcomm : R0 * Matrix.diagonal d = Matrix.diagonal d * R0 := by
    rw [hsum, mul_add, add_mul, hc]
  have hR0 := diag_of_comm hd hcomm
  set r : Fin n → R := fun i => R0 i i with hr
  have hUd : U = Matrix.diagonal (fun i => d i - r i) := by
    rw [show U = Matrix.diagonal d - R0 by rw [hsum]; abel, hR0, Matrix.diagonal_sub]
  obtain ⟨V, hV⟩ := hU.exists_right_inv
  intro i
  have hui : IsUnit (d i - r i) := by
    have e := congrFun (congrFun hV i) i
    rw [hUd, Matrix.diagonal_mul, Matrix.one_apply_eq] at e
    exact IsUnit.of_mul_eq_one _ e
  have hri : r i = 0 ∨ IsUnit (r i) := by
    have e := congrFun (congrFun hRW i) i
    rw [hR0, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq] at e
    have : r i * (r i * W i i - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (IsUnit.of_mul_eq_one (W i i) (sub_eq_zero.1 h0))
  rcases hri with h0 | h0
  · left
    simpa [h0] using hui
  · right
    exact ⟨r i, d i - r i, h0, hui, by ring⟩

theorem diag_sclearSR_of [IsDomain R] {n : ℕ} {d : Fin n → R}
    (h : ∀ i, IsUnit (d i) ∨ IsTwoGood (d i)) : IsSClearSR (Matrix.diagonal d) := by
  have key : ∀ i, ∃ r u : R, (r = 0 ∨ IsUnit r) ∧ IsUnit u ∧ d i = r + u := by
    intro i
    rcases h i with h1 | ⟨u, v, hu, hv, e⟩
    · exact ⟨0, d i, Or.inl rfl, h1, by ring⟩
    · exact ⟨u, v, Or.inr hu, hv, e⟩
  choose r u hr hu hd using key
  have hx : ∀ i, ∃ x : R, r i * r i * x = r i ∧ x * (r i * r i) = r i := by
    intro i
    rcases hr i with h0 | ⟨U, hU⟩
    · exact ⟨0, by simp [h0], by simp [h0]⟩
    · refine ⟨↑U⁻¹, ?_, ?_⟩ <;> rw [← hU]
      · rw [mul_assoc, Units.mul_inv, mul_one]
      · rw [← mul_assoc, Units.inv_mul, one_mul]
  choose x hx1 hx2 using hx
  refine ⟨Matrix.diagonal r, Matrix.diagonal u, ⟨⟨Matrix.diagonal x, ?_⟩, Matrix.diagonal x, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext hx1)
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext hx2)
  · refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.2 hu
  · rw [Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext hd)
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem diagonal_crit_main [IsDomain R] (n : ℕ) (_hn : 2 ≤ n)
    (d : Fin n → R) (hd : Function.Injective d) (P Q A : Matrix (Fin n) (Fin n) R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * Matrix.diagonal d * Q) :
    (IsSClearUR A ↔ IsSClearSR A) ∧
    (IsSClearSR A ↔ ∀ i, IsUnit (d i) ∨ IsTwoGood (d i)) := by
  have hback : Q * A * P = Matrix.diagonal d := by
    rw [hA]
    calc Q * (P * Matrix.diagonal d * Q) * P = (Q * P) * Matrix.diagonal d * (Q * P) := by
          simp only [mul_assoc]
      _ = Matrix.diagonal d := by rw [hQP, one_mul, mul_one]
  have hUR : IsSClearUR A → ∀ i, IsUnit (d i) ∨ IsTwoGood (d i) := by
    intro h
    apply diag_sclearUR_imp hd
    rw [← hback]
    exact sclearUR_map (conjHom Q P hPQ hQP) h
  have hSR : (∀ i, IsUnit (d i) ∨ IsTwoGood (d i)) → IsSClearSR A := by
    intro h
    rw [hA]
    exact sclearSR_map (conjHom P Q hQP hPQ) (diag_sclearSR_of h)
  exact ⟨⟨fun h => hSR (hUR h), (hierarchy_main A).2.2.1⟩,
    ⟨fun h => hUR ((hierarchy_main A).2.2.1 h), hSR⟩⟩

end Diagonal

section StrictSep

variable {R : Type*} [CommRing R] [IsDomain R]

theorem strict_sep_core (p : R) (hp0 : p ≠ 0) (h : IsSClearSR !![p + 1, 1; 0, 1]) :
    ∃ b d : R, IsUnit (1 - d) ∧ IsUnit (p + 1 - (p * b + d)) ∧
      ((d = 0 ∧ b = 0) ∨ (d = 0 ∧ IsUnit p) ∨
        (IsUnit d ∧ (p * b + d = 0 ∨ IsUnit (p * b + d)))) := by
  obtain ⟨Rr, U, ⟨⟨X, hX⟩, -⟩, hU, hsum, hc⟩ := h
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : R, Rr = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two Rr⟩
  obtain ⟨x1, x2, x3, x4, rfl⟩ : ∃ x1 x2 x3 x4 : R, X = !![x1, x2; x3, x4] :=
    ⟨_, _, _, _, Matrix.eta_fin_two X⟩
  have hcA : !![a, b; c, d] * !![p + 1, 1; 0, 1] = !![p + 1, 1; 0, 1] * !![a, b; c, d] := by
    rw [hsum, mul_add, add_mul, hc]
  have hUe : U = !![p + 1 - a, 1 - b; -c, 1 - d] := by
    rw [show U = !![p + 1, 1; 0, 1] - !![a, b; c, d] by rw [hsum]; abel]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  subst hUe
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at hcA
  have e10 := congrFun (congrFun hcA 1) 0
  have e01 := congrFun (congrFun hcA 0) 1
  simp at e10 e01
  have hc0 : c = 0 := by
    have : c * p = 0 := by linear_combination e10
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hp0
  subst hc0
  have ha : a = p * b + d := by linear_combination e01
  subst ha
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hU
  rw [Matrix.det_fin_two_of] at hdet
  simp only [neg_zero, mul_zero, sub_zero] at hdet
  obtain ⟨hu2, hu1⟩ := IsUnit.mul_iff.1 hdet
  refine ⟨b, d, hu1, hu2, ?_⟩
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at hX
  have f00 := congrFun (congrFun hX 0) 0
  have f01 := congrFun (congrFun hX 0) 1
  have f10 := congrFun (congrFun hX 1) 0
  have f11 := congrFun (congrFun hX 1) 1
  simp at f00 f01 f10 f11
  by_cases hd : d = 0
  · subst hd
    by_cases hb : b = 0
    · exact Or.inl ⟨rfl, hb⟩
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have : b * (p * (p * b * x2 + b * x4) - 1) = 0 := by linear_combination f01
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hb
      · exact IsUnit.of_mul_eq_one _ (sub_eq_zero.1 h)
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · have : d * (d * x4 - 1) = 0 := by linear_combination f11
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd
      · exact IsUnit.of_mul_eq_one _ (sub_eq_zero.1 h)
    · have hx3 : x3 = 0 := f10.resolve_left hd
      subst hx3
      have : (p * b + d) * ((p * b + d) * x1 - 1) = 0 := by linear_combination f00
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (IsUnit.of_mul_eq_one _ (sub_eq_zero.1 h))

omit [IsDomain R] in
theorem sclearUR_Ap (p : R) : IsSClearUR !![p + 1, 1; 0, 1] := by
  have hidem : IsIdempotentElem (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) := by
    unfold IsIdempotentElem
    rw [Matrix.mul_fin_two]
    simp
  have hunit : IsUnit (!![p, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  refine ⟨!![p, 1; 0, 0], 1, (ureg_char_main _).2 ⟨_, _, hidem, hunit, ?_⟩, isUnit_one, ?_,
    by rw [mul_one, one_mul]⟩
  · rw [Matrix.mul_fin_two]
    simp
  · rw [Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem strict_sep_main (p : R) (hp0 : p ≠ 0) (hpu : ¬ IsUnit p) :
    IsSClearUR !![p + 1, 1; 0, 1] ∧
    (¬ IsTwoGood (1 : R) → ¬ IsUnit (p + 1) → ¬ IsSClearSR !![p + 1, 1; 0, 1]) := by
  refine ⟨sclearUR_Ap p, fun h1 hp1 h => ?_⟩
  obtain ⟨b, d, hu1, hu2, hcase⟩ := strict_sep_core p hp0 h
  rcases hcase with ⟨rfl, rfl⟩ | ⟨-, hp⟩ | ⟨hd, -⟩
  · exact hp1 (by simpa using hu2)
  · exact hpu hp
  · exact h1 ⟨d, 1 - d, hd, hu1, by ring⟩

theorem poly_unit_coeff_one {k : Type*} [Field k] {q : Polynomial k} (h : IsUnit q) :
    q.coeff 1 = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.1 h
  simp

theorem strict_sep_poly_main {k : Type*} [Field k] :
    IsSClearUR !![(Polynomial.X : Polynomial k) + 1, 1; 0, 1] ∧
    ¬ IsSClearSR !![(Polynomial.X : Polynomial k) + 1, 1; 0, 1] := by
  refine ⟨sclearUR_Ap _, fun h => ?_⟩
  obtain ⟨b, d, -, hu2, hcase⟩ := strict_sep_core _ Polynomial.X_ne_zero h
  have c2 := poly_unit_coeff_one hu2
  rcases hcase with ⟨rfl, rfl⟩ | ⟨-, hp⟩ | ⟨hd, hcase⟩
  · simp [Polynomial.coeff_X, Polynomial.coeff_one] at c2
  · exact Polynomial.not_isUnit_X hp
  · have cd := poly_unit_coeff_one hd
    have hb : b.coeff 0 = 1 := by
      simp [Polynomial.coeff_X, Polynomial.coeff_one, cd] at c2
      linear_combination -c2
    have c3 : (Polynomial.X * b + d).coeff 1 = 1 := by
      simp [cd, hb]
    rcases hcase with h0 | h0
    · rw [h0] at c3
      simp at c3
    · rw [poly_unit_coeff_one h0] at c3
      exact zero_ne_one c3

end StrictSep

section A3

theorem a3_witness_main :
    !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2] =
      !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] + !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] ^ 2 ∧
    IsStrongly2Good !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2] ∧
    (!![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2]).det = 4 ∧
    (1 - !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2]).det = 4 := by
  have hsum : !![(0 : ℤ), 1, 1; 1, -2, -1; 1, 1, -2] =
      !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] + !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] ^ 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  have hU : IsUnit !![(0 : ℤ), 0, 1; 1, 0, -2; 0, 1, 0] := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    simp
  refine ⟨hsum, ⟨_, _, hU, hU.pow 2, hsum, (Commute.self_pow _ 2).eq⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp
  · rw [Matrix.det_fin_three]
    simp

end A3

section Counterexample

/-- Lemma 4.1 of the paper, as printed, fails over the noncommutative ring `M₂(𝔽₂)`. -/
theorem lemma41_printed_fails :
    ∃ A : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)), IsUpper A ∧
      (∃ e₁ e₂ v₁ v₂ : Matrix (Fin 2) (Fin 2) (ZMod 2), IsIdempotentElem e₁ ∧
        IsIdempotentElem e₂ ∧ IsUnit v₁ ∧ IsUnit v₂ ∧ A 0 0 = e₁ * v₁ ∧ A 1 1 = e₂ * v₂ ∧
        (1 - e₁) * A 0 1 * (1 - e₂) = 0) ∧
      ¬ IsUnitRegularT2 A := by
  refine ⟨!![0, !![0, 0; 0, 1]; 0, !![0, 0; 1, 0]], isUpper_t2 _ _ _,
    ⟨0, !![0, 0; 0, 1], 1, !![0, 1; 1, 0], IsIdempotentElem.zero, ?_, isUnit_one, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · unfold IsIdempotentElem
    rw [Matrix.mul_fin_two]
    simp
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  · simp
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Matrix.mul_fin_two]
    simp
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, sub_zero, one_mul]
    rw [Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [t2_ureg_abd]
    rintro ⟨-, -, s, t, h⟩
    have e := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e

end Counterexample

end RomanivSagan2026.Lib

open RomanivSagan2026 Matrix

theorem solution {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hA : IsUpper A) :
    IsSClearURT2 A ↔ ∃ e₁ e₂ v₁ v₂ u₁ u₂ y : R,
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ IsUnit v₁ ∧ IsUnit v₂ ∧
      IsUnit u₁ ∧ IsUnit u₂ ∧
      A 0 0 = e₁ * v₁ + u₁ ∧ A 1 1 = e₂ * v₂ + u₂ ∧
      e₁ * v₁ * u₁ = u₁ * (e₁ * v₁) ∧ e₂ * v₂ * u₂ = u₂ * (e₂ * v₂) ∧
      (1 - e₁) * y * (1 - e₂) = 0 ∧
      A 0 0 * y - y * A 1 1 = e₁ * v₁ * A 0 1 - A 0 1 * (e₂ * v₂) := by
  exact RomanivSagan2026.Lib.sylvester_comm A hA
