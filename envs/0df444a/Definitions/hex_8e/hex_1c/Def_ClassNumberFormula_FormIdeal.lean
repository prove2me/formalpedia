-- Prove2me | Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
-- name    : ClassNumberFormula_FormIdeal
-- status  : Definition
-- author  : @pageman
-- created : 2026-11-30T14:50:29.216769+00:00
-- url     : https://prove2.me/theorems/8e1c2cf3-0598-5be2-9fcf-ea2ea443b17d

import Mathlib
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber

open NumberField Polynomial

namespace ClassNumberFormula

/-- The discriminant attached to the squarefree kernel `m`: `m` itself if
`m ≡ 1 (mod 4)`, and `4m` otherwise. This is the discriminant of `ℚ(√m)`. -/
def quadDisc (m : ℤ) : ℤ := if m % 4 = 1 then m else 4 * m

/-- `√d` inside the quadratic model `K = AdjoinRoot (X² - m)`, where
`d = quadDisc m`: the root itself if `m % 4 = 1` (so `d = m`), and twice the
root otherwise (so `d = 4m`). -/
noncomputable def quadSqrtD (m : ℤ) : AdjoinRoot (X ^ 2 - C (m : ℚ)) :=
  if m % 4 = 1 then AdjoinRoot.root _ else 2 * AdjoinRoot.root _

/-- The square of `√d` in the model is `d`. -/
theorem quadSqrtD_sq (m : ℤ) :
    (quadSqrtD m) ^ 2 = (quadDisc m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
  have hroot : (AdjoinRoot.root (X ^ 2 - C (m : ℚ))) ^ 2
      = (m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
    have h := AdjoinRoot.mk_self (f := X ^ 2 - C (m : ℚ))
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    have h2 := sub_eq_zero.mp h
    rw [h2]
    rfl
  by_cases h : m % 4 = 1
  · simp only [quadSqrtD, quadDisc, h, if_true]
    exact hroot
  · simp only [quadSqrtD, quadDisc, h, if_false]
    have : (2 * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) ^ 2
        = 4 * ((m : ℤ) : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
      rw [mul_pow, hroot]
      ring
    rw [this]
    push_cast
    ring

namespace BinaryQuadForm

/-- The generator `β = (b + √d)/2` of the ideal of a form `f = (a, b, c)` of
discriminant `d = quadDisc m`, inside the model `K = AdjoinRoot (X² - m)`.
This is the classical generator: the ideal of `f` is `aℤ + βℤ`. -/
noncomputable def beta (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]
    (f : BinaryQuadForm) : AdjoinRoot (X ^ 2 - C (m : ℚ)) :=
  ((f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) + quadSqrtD m) / 2

/-- `β` is an algebraic integer: it satisfies `β² - bβ + ac = 0`, since
`β² - bβ = ((√d)² - b²)/4 = -ac` by the discriminant relation `b² - 4ac = d`. -/
theorem beta_isIntegral (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) :
    IsIntegral ℤ (f.beta m) := by
  classical
  have hs : (quadSqrtD m) ^ 2 = (quadDisc m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := quadSqrtD_sq m
  have hd : (f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) ^ 2 - 4 * (f.a : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.c : AdjoinRoot (X ^ 2 - C (m : ℚ)))
      = (quadDisc m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
    have h := hf
    rw [BinaryQuadForm.disc] at h
    have h2 : ((f.b ^ 2 - 4 * f.a * f.c : ℤ) : AdjoinRoot (X ^ 2 - C (m : ℚ))) = (quadDisc m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
      rw [h]
    have h3 : (f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) ^ 2 - 4 * (f.a : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.c : AdjoinRoot (X ^ 2 - C (m : ℚ)))
        = ((f.b ^ 2 - 4 * f.a * f.c : ℤ) : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
      norm_cast
    rw [h3, h2]
  have hβ : (f.beta m) ^ 2 - (f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.beta m)
      + (f.a : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.c : AdjoinRoot (X ^ 2 - C (m : ℚ))) = 0 := by
    have h4 : 4 * ((f.beta m) ^ 2 - (f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.beta m)
        + (f.a : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.c : AdjoinRoot (X ^ 2 - C (m : ℚ)))) = 0 := by
      show 4 * ((((f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) + quadSqrtD m) / 2) ^ 2
        - (f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (((f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) + quadSqrtD m) / 2)
        + (f.a : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.c : AdjoinRoot (X ^ 2 - C (m : ℚ)))) = 0
      linear_combination hs - hd
    have h4ne : (4 : AdjoinRoot (X ^ 2 - C (m : ℚ))) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h4).resolve_left h4ne
  refine ⟨X ^ 2 - C f.b * X + C (f.a * f.c), ?_, ?_⟩
  · rw [show (X ^ 2 - C f.b * X + C (f.a * f.c) : ℤ[X])
        = X ^ 2 + (C (f.a * f.c) - C f.b * X) by ring]
    apply Polynomial.monic_X_pow_add
    have hdeg : (C (f.a * f.c) - C f.b * X : ℤ[X]).degree ≤ 1 :=
      (degree_sub_le _ _).trans
        (max_le (degree_C_le.trans (by exact_mod_cast (by norm_num : (0 : ℕ) ≤ 1)))
          (degree_C_mul_X_le f.b))
    exact hdeg.trans_lt (by exact_mod_cast (by norm_num : (1 : ℕ) < 2))
  · simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, map_mul]
    show (f.beta m) ^ 2 - (f.b : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.beta m)
      + (f.a : AdjoinRoot (X ^ 2 - C (m : ℚ))) * (f.c : AdjoinRoot (X ^ 2 - C (m : ℚ))) = 0
    exact hβ

/-- `β` as an element of the ring of integers of the model. -/
noncomputable def betaSub (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) :
    𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ))) :=
  ⟨f.beta m, f.beta_isIntegral m hf⟩

/-- The ideal of a form: `I(f) = aℤ + βℤ ⊆ 𝓞 K`, for `f` of discriminant
`quadDisc m`. -/
noncomputable def formIdeal (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) :
    Ideal (𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))) :=
  Ideal.span {(f.a : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))), f.betaSub m hf}

/-- A ℤ-basis `e` of an ideal `I` is *oriented* (relative to the integral
basis `b`) if the determinant of `e` relative to `b` is `+absNorm I`. -/
def OrientedBasis (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ))))}
    (e : Module.Basis (Fin 2) ℤ I) : Prop :=
  Matrix.det (fun i j => b.repr (e j : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))) i)
    = (I.absNorm : ℤ)

/-- The binary quadratic form of an ideal basis: the norm form of `I` in the
basis `e`, divided by `absNorm I`. The coefficients are integers (the
divisibility is a theorem, not part of the definition); integer division is
used, as in the platform's `pellU`/`pellT`. -/
noncomputable def ofIdealBasis (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]
    {I : Ideal (𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ))))}
    (e : Module.Basis (Fin 2) ℤ I) : BinaryQuadForm where
  a := Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))) / (I.absNorm : ℤ)
  b := (Algebra.norm ℤ ((e 0 : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ))))
          + (e 1 : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))))
        - Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ))))
        - Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ))))) / (I.absNorm : ℤ)
  c := Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (X ^ 2 - C (m : ℚ)))) / (I.absNorm : ℤ)

end BinaryQuadForm

end ClassNumberFormula


