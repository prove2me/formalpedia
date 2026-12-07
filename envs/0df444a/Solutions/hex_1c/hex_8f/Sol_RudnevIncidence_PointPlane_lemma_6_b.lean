-- Prove2me | solution 1 for RudnevIncidence.PointPlane.lemma_6_b
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:08:41.551461+00:00
-- url     : https://prove2.me/submissions/11195de7-c35e-4d18-b28c-a4ebfe399296

import Mathlib
import Definitions.hex_f5.hex_88.Def_RudnevIncidence_PointPlane_Setting

set_option autoImplicit false

namespace RudnevIncidence.PointPlane

open Classical Projectivization
open scoped LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

lemma li_of (q u : Fin 4 → F) (i j : Fin 4) (hq : q i = 1) (hu : u i = 0) (hj : u j ≠ 0)
    (hqj : q j = 0) : LinearIndependent F ![q, u] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrFun h i
  have h2 := congrFun h j
  simp [hq, hu, hqj] at h1 h2
  subst h1
  exact ⟨rfl, by simpa [hj] using h2⟩

/-- Every nonzero vector on the Klein quadric is a Plücker vector of a line. -/
lemma decomp (W : Fin 6 → F) (hW : W ≠ 0) (hk : klein W = 0) :
    ∃ q u : Fin 4 → F, LinearIndependent F ![q, u] ∧ plucker q u = W := by
  simp only [klein] at hk
  by_cases h0 : W 0 ≠ 0
  · refine ⟨![1, 0, -W 5 / W 0, W 4 / W 0], ![0, W 0, W 1, W 2],
      li_of _ _ 0 1 (by simp) (by simp) (by simpa using h0) (by simp), ?_⟩
    ext i; fin_cases i <;> simp [plucker] <;> field_simp <;> first | ring1 | linear_combination (-2 : F) * hk | linear_combination hk | linear_combination -hk
  by_cases h1 : W 1 ≠ 0
  · refine ⟨![1, W 5 / W 1, 0, -W 3 / W 1], ![0, W 0, W 1, W 2],
      li_of _ _ 0 2 (by simp) (by simp) (by simpa using h1) (by simp), ?_⟩
    ext i; fin_cases i <;> simp [plucker] <;> field_simp <;> first | ring1 | linear_combination (-2 : F) * hk | linear_combination hk | linear_combination -hk
  by_cases h2 : W 2 ≠ 0
  · refine ⟨![1, -W 4 / W 2, W 3 / W 2, 0], ![0, W 0, W 1, W 2],
      li_of _ _ 0 3 (by simp) (by simp) (by simpa using h2) (by simp), ?_⟩
    ext i; fin_cases i <;> simp [plucker] <;> field_simp <;> first | ring1 | linear_combination (-2 : F) * hk | linear_combination hk | linear_combination -hk
  push Not at h0 h1 h2
  by_cases h3 : W 3 ≠ 0
  · refine ⟨![0, -W 4 / W 3, 1, 0], ![0, -W 5, 0, W 3],
      li_of _ _ 2 3 (by simp) (by simp) (by simpa using h3) (by simp), ?_⟩
    ext i; fin_cases i <;> simp [plucker, h0, h1, h2] <;> field_simp
  by_cases h4 : W 4 ≠ 0
  · refine ⟨![0, 0, -W 5 / W 4, 1], ![0, W 4, -W 3, 0],
      li_of _ _ 3 1 (by simp) (by simp) (by simpa using h4) (by simp), ?_⟩
    ext i; fin_cases i <;> simp [plucker, h0, h1, h2] <;> field_simp
  by_cases h5 : W 5 ≠ 0
  · refine ⟨![0, 1, 0, -W 3 / W 5], ![0, 0, W 5, -W 4],
      li_of _ _ 1 2 (by simp) (by simp) (by simpa using h5) (by simp), ?_⟩
    ext i; fin_cases i <;> simp [plucker, h0, h1, h2] <;> field_simp
  push Not at h3 h4 h5
  exact absurd (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]) hW

lemma main [IsAlgClosed F] (U₁ U₂ : Fin 6 → F)
    (h₁ : NonTangent U₁) (h₁₂ : LinearIndependent F ![U₁, U₂]) :
    ∃ q u : Fin 4 → F, LinearIndependent F ![q, u] ∧
      ∀ L' : Fin 6 → F, klein L' = 0 →
        (L' ∈ hyperplane U₁ ⊓ hyperplane U₂ ↔
          L' ∈ hyperplane U₁ ⊓ tangentHyperplane (plucker q u)) := by
  set V₁ := polarCovector U₁
  set V₂ := polarCovector U₂
  have ha : klein V₁ ≠ 0 := by
    intro h; apply h₁; simp only [klein, V₁, polarCovector] at h
    simp at h; linear_combination h
  set a := klein V₁
  set b := recip V₂ V₁
  set c := klein V₂
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (by rw [Polynomial.degree_quadratic ha]; decide)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at ht
  set W := V₂ + t • V₁
  have hpol : polarCovector W = U₂ + t • U₁ := by
    ext i; fin_cases i <;> simp [W, V₁, V₂, polarCovector]
  have hkW : klein W = 0 := by
    simp only [W, a, b, c, klein, recip, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
    linear_combination ht
  have hW : W ≠ 0 := by
    intro h
    have h' := hpol
    rw [h] at h'
    have : polarCovector (0 : Fin 6 → F) = 0 := by
      ext i; fin_cases i <;> simp [polarCovector]
    rw [this] at h'
    have := (LinearIndependent.pair_iff.mp h₁₂) t 1 (by rw [one_smul, add_comm, h'])
    exact one_ne_zero this.2
  obtain ⟨q, u, hqu, hp⟩ := decomp W hW hkW
  refine ⟨q, u, hqu, fun L' _ => ?_⟩
  rw [hp]
  simp only [Submodule.mem_inf, tangentHyperplane, hpol]
  change (U₁ ⬝ᵥ L' = 0 ∧ U₂ ⬝ᵥ L' = 0) ↔ (U₁ ⬝ᵥ L' = 0 ∧ (U₂ + t • U₁) ⬝ᵥ L' = 0)
  rw [add_dotProduct, smul_dotProduct]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]; simp⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1] at h2; simpa using h2

end RudnevIncidence.PointPlane

open RudnevIncidence.PointPlane in
theorem solution {F : Type*} [Field F] [IsAlgClosed F] (U₁ U₂ : Fin 6 → F)
    (h₁ : NonTangent U₁) (h₁₂ : LinearIndependent F ![U₁, U₂]) :
    ∃ q u : Fin 4 → F, LinearIndependent F ![q, u] ∧
      ∀ L' : Fin 6 → F, klein L' = 0 →
        (L' ∈ hyperplane U₁ ⊓ hyperplane U₂ ↔
          L' ∈ hyperplane U₁ ⊓ tangentHyperplane (plucker q u)) :=
  main U₁ U₂ h₁ h₁₂

#print axioms solution
