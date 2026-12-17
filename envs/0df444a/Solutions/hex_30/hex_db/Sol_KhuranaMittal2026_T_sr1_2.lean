-- Prove2me | solution 2 for KhuranaMittal2026.T_sr1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:24:45.033576+00:00
-- url     : https://prove2.me/submissions/5a5a54e3-0d0f-4458-a614-9d7ef848e217

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib
namespace KhuranaMittal2026

theorem _root_.solution {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (δ₁ δ₂ : Derivation ℤ A K) (hinj : Function.Injective (algebraMap A K))
    (hkill : ∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) (hA : StableRangeOne A) :
    StableRangeOne (Tring δ₁ δ₂) := by
  have hunit : ∀ (u : A) (m : K), IsUnit u → ∀ h : tmat δ₁ δ₂ u m ∈ Tring δ₁ δ₂,
      IsUnit (⟨tmat δ₁ δ₂ u m, h⟩ : Tring δ₁ δ₂) := by
    intro u m hu h
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    have hvu : v * u = 1 := by rw [mul_comm]; exact huv
    have hv : IsUnit v := isUnit_iff_exists_inv.mpr ⟨u, hvu⟩
    obtain ⟨h1u, h2u⟩ := hkill u hu
    obtain ⟨h1v, h2v⟩ := hkill v hv
    have hK : algebraMap A K u * algebraMap A K v = 1 := by rw [← map_mul, huv, map_one]
    refine ⟨⟨⟨tmat δ₁ δ₂ u m, h⟩, ⟨tmat δ₁ δ₂ v (-(m * algebraMap A K v * algebraMap A K v)), v, _, rfl⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one, tmat_mul]
      rw [huv, h1u, ← tmat_one δ₁ δ₂]
      congr 1
      linear_combination (-(m * algebraMap A K v)) * hK
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one, tmat_mul]
      rw [hvu, h1v, ← tmat_one δ₁ δ₂]
      congr 1
      linear_combination (-(m * algebraMap A K v)) * hK
  rintro ⟨_, a, m, rfl⟩ ⟨_, b, n, rfl⟩ ⟨⟨_, r, p, rfl⟩, ⟨_, s, q, rfl⟩, h⟩
  have h00 := congrArg (fun M : Tring δ₁ δ₂ => (M : Matrix (Fin 3) (Fin 3) K) 0 0) h
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, OneMemClass.coe_one, tmat_mul, tmat_add] at h00
  have hrs : a * r + b * s = 1 := by
    apply hinj
    simpa [tmat] using h00
  obtain ⟨c, hc⟩ := hA a b ⟨r, s, hrs⟩
  refine ⟨⟨tmat δ₁ δ₂ c 0, c, 0, rfl⟩, ?_⟩
  have e : ((⟨tmat δ₁ δ₂ a m, a, m, rfl⟩ : Tring δ₁ δ₂) + ⟨tmat δ₁ δ₂ b n, b, n, rfl⟩ * ⟨tmat δ₁ δ₂ c 0, c, 0, rfl⟩)
      = ⟨tmat δ₁ δ₂ (a + b * c) (m + (algebraMap A K b * 0 + δ₁ b * δ₂ c + n * algebraMap A K c)),
          _, _, rfl⟩ := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, tmat_mul, tmat_add]
  rw [e]
  exact hunit _ _ hc _

end KhuranaMittal2026

