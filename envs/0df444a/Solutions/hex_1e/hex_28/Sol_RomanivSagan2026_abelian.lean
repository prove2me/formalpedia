-- Prove2me | solution 1 for RomanivSagan2026.abelian
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:10:32.33781+00:00
-- url     : https://prove2.me/submissions/2dc5c3c9-a96e-4c9f-9964-281d06a2d72a

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

open RomanivSagan2026

theorem sreg_imp_ureg {R : Type*} [Ring R] (r : R) (h : IsStronglyRegular r) :
    IsUnitRegular r := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have hyx : y * r = r * x := by
    calc y * r = y * (r * r * x) := by rw [hx]
      _ = y * (r * r) * x := by simp only [mul_assoc]
      _ = r * x := by rw [hy]
  have hrxr : r * x * r = r := by rw [← hyx, mul_assoc, hy]
  have hre : r * (r * x) = r := by rw [← mul_assoc, hx]
  have hee : r * x * (r * x) = r * x := by rw [← mul_assoc, hrxr]
  have hsr : r * x * x * r = r * x := by
    calc r * x * x * r = r * x * (x * r) := by simp only [mul_assoc]
      _ = y * r * (x * r) := by rw [hyx]
      _ = y * (r * x * r) := by simp only [mul_assoc]
      _ = y * r := by rw [hrxr]
      _ = r * x := hyx
  have hrs : r * (r * x * x) = r * x := by rw [← mul_assoc, ← mul_assoc, hx]
  have hes : r * x * (r * x * x) = r * x * x := by rw [← mul_assoc, hee]
  have hse : r * x * x * (r * x) = r * x * x := by rw [← mul_assoc, hsr]
  set e := r * x with he_def
  set s := r * x * x with hs_def
  have hu1 : (r + 1 - e) * (s + 1 - e) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hrs, hre, hes, hee]
    abel
  have hu2 : (s + 1 - e) * (r + 1 - e) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hsr, hse, hrxr, hee]
    abel
  have heu : e * (r + 1 - e) = r := by
    simp only [mul_add, mul_sub, mul_one, hrxr, hee]
    abel
  -- r = e * u with u := r + 1 - e a unit, so r * u⁻¹ * r = e * e * u = r
  refine ⟨s + 1 - e, ⟨⟨s + 1 - e, r + 1 - e, hu2, hu1⟩, rfl⟩, ?_⟩
  calc r * (s + 1 - e) * r = e * (r + 1 - e) * (s + 1 - e) * r := by rw [heu]
    _ = e * ((r + 1 - e) * (s + 1 - e)) * r := by simp only [mul_assoc]
    _ = r := by rw [hu1, mul_one, hrxr]

theorem ureg_imp_sreg {R : Type*} [Ring R] (hR : RomanivSagan2026.IsAbelianRing R) (r : R)
    (h : IsUnitRegular r) : IsStronglyRegular r := by
  obtain ⟨v, -, hr⟩ := h
  have he : IsIdempotentElem (r * v) := by
    show r * v * (r * v) = r * v
    rw [← mul_assoc, hr]
  have hf : IsIdempotentElem (v * r) := by
    show v * r * (v * r) = v * r
    rw [mul_assoc, ← mul_assoc r v r, hr]
  have hre : r * (r * v) = r := by rw [← hR _ he r, hr]
  have hrf : r * (v * r) = r := by rw [← mul_assoc, hr]
  have hfr : v * r * r = r := by rw [hR _ hf r, hrf]
  have hevr : r * v * r = r := hr
  -- x := v v r, y := r v v, using that r v and v r are central idempotents
  refine ⟨⟨v * v * r, ?_⟩, ⟨r * v * v, ?_⟩⟩
  · calc r * r * (v * v * r) = r * (r * v) * (v * r) := by simp only [mul_assoc]
      _ = r := by rw [hre, hrf]
  · calc r * v * v * (r * r) = r * v * (v * r * r) := by simp only [mul_assoc]
      _ = r := by rw [hfr, hevr]

theorem solution {R : Type*} [Ring R] (hR : RomanivSagan2026.IsAbelianRing R) :
    (∀ r : R, RomanivSagan2026.IsUnitRegular r ↔ RomanivSagan2026.IsStronglyRegular r) ∧
    ∀ a : R, RomanivSagan2026.IsSClearUR a ↔ RomanivSagan2026.IsSClearSR a := by
  have key : ∀ r : R, IsUnitRegular r ↔ IsStronglyRegular r :=
    fun r => ⟨ureg_imp_sreg hR r, sreg_imp_ureg r⟩
  refine ⟨key, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨r, u, hr, hu, ha, hc⟩
    exact ⟨r, u, (key r).1 hr, hu, ha, hc⟩
  · rintro ⟨r, u, hr, hu, ha, hc⟩
    exact ⟨r, u, (key r).2 hr, hu, ha, hc⟩
