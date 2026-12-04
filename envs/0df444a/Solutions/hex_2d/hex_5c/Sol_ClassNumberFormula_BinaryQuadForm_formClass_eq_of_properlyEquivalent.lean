-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.formClass_eq_of_properlyEquivalent
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:55:23.156234+00:00
-- url     : https://prove2.me/submissions/d9bd256c-0b26-4435-a55c-df00b69ed6ac

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

open ClassNumberFormula in
theorem solution (d : ℤ) (hd : d < 0)
    (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hdisc : quadDisc m = d)
    (f g : BinaryQuadForm) (hf : f.disc = d) (hg : g.disc = d)
    (hf0 : f.a ≠ 0) (hg0 : g.a ≠ 0)
    (hfnz : f.formIdeal m (hdisc ▸ hf) ≠ 0) (hgnz : g.formIdeal m (hdisc ▸ hg) ≠ 0)
    (h : BinaryQuadForm.ProperlyEquivalent f g) :
    ClassGroup.mk0 ⟨g.formIdeal m (hdisc ▸ hg), mem_nonZeroDivisors_iff_ne_zero.mpr hgnz⟩ =
      ClassGroup.mk0 ⟨f.formIdeal m (hdisc ▸ hf), mem_nonZeroDivisors_iff_ne_zero.mpr hfnz⟩ := by
  classical
  subst hdisc
  obtain ⟨γ, rfl⟩ := h
  set p : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with hp
  set q : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hq
  set r : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hr
  set s : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hs
  have hdetZ : p * s - q * r = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hga : (f.comp γ).a = f.a * p ^ 2 + f.b * p * r + f.c * r ^ 2 := rfl
  have hgb : (f.comp γ).b = 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s := rfl
  -- the quadratic relation for β in K
  have hSK : (quadSqrtD m) ^ 2 = (quadDisc m : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := quadSqrtD_sq m
  have hdK : (f.b : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ^ 2 - 4 * (f.a : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * (f.c : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = (quadDisc m : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    rw [← hf, BinaryQuadForm.disc]; push_cast; ring
  have hβK : (f.beta m) ^ 2 = (f.b : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * f.beta m - (f.a : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * (f.c : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    simp only [BinaryQuadForm.beta]
    linear_combination (1 / 4 : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * hSK - (1 / 4 : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * hdK
  have hdetK : (p : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * s - q * r = 1 := by exact_mod_cast hdetZ
  have hβ'K : (f.comp γ).beta m = f.beta m + ((f.a * p * q + f.b * q * r + f.c * r * s : ℤ) : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    simp only [BinaryQuadForm.beta, hgb]
    push_cast
    linear_combination ((f.b : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) / 2) * hdetK
  -- transfer to the ring of integers
  set A : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := (f.a : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) with hA
  set B : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := f.betaSub m hf with hB
  set B' : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := (f.comp γ).betaSub m hg with hB'
  have hBsq : B ^ 2 = (f.b : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * B - A * (f.c : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    apply RingOfIntegers.ext
    have : ((B : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = f.beta m := rfl
    simp only [map_pow, map_sub, map_mul, map_intCast, this, hA]
    exact hβK
  have hB'eq : B' = B + ((f.a * p * q + f.b * q * r + f.c * r * s : ℤ) : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    apply RingOfIntegers.ext
    have h1 : ((B : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = f.beta m := rfl
    have h2 : ((B' : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = (f.comp γ).beta m := rfl
    simp only [map_add, map_intCast, h1, h2]
    exact hβ'K
  have hdet : (p : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * s - q * r = 1 := by exact_mod_cast hdetZ
  set A' : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ((f.comp γ).a : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) with hA'
  have hA'eq : A' = A * p ^ 2 + (f.b : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * p * r + (f.c : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) * r ^ 2 := by
    rw [hA', hga, hA]; push_cast; ring
  set P : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := (p : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) with hP
  set Q : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := (q : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) with hQ
  set R : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := (r : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) with hR
  set S : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := (s : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) with hS
  set δ : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := P * A + R * ((f.b : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) - B) with hδ
  have h1 : δ * (P * A + R * B) = A * A' := by
    rw [hA'eq, hδ]
    linear_combination (-R ^ 2) * hBsq
  have h2 : δ * (Q * A + S * B) = A * B' := by
    rw [hB'eq, hδ]; push_cast
    linear_combination (-R * S) * hBsq + (A * B) * hdet
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf0
  have hA'0 : A' ≠ 0 := by rw [hA']; exact_mod_cast hg0
  have hδ0 : δ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hA0 hA'0 h1.symm
  rw [ClassGroup.mk0_eq_mk0_iff]
  refine ⟨A, δ, hA0, hδ0, ?_⟩
  show Ideal.span {A} * Ideal.span {A', B'} = Ideal.span {δ} * Ideal.span {A, B}
  rw [Ideal.span_mul_span', Ideal.span_mul_span', Set.singleton_mul, Set.singleton_mul,
    Set.image_pair, Set.image_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_pair.mpr ⟨P, R, by rw [← h1]; ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨Q, S, by rw [← h2]; ring⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · refine Ideal.mem_span_pair.mpr ⟨S, -R, ?_⟩
      rw [← h1, ← h2]
      linear_combination (δ * A) * hdet
    · refine Ideal.mem_span_pair.mpr ⟨-Q, P, ?_⟩
      rw [← h1, ← h2]
      linear_combination (δ * B) * hdet
