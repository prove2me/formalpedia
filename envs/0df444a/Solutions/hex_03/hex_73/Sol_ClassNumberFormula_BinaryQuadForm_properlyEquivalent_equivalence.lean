-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.properlyEquivalent_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:10.679125+00:00
-- url     : https://prove2.me/submissions/8f35f1bd-19d3-4a49-98a9-77bf7aad6b84

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

private lemma comp_one' (f : BinaryQuadForm) : f.comp 1 = f := by
  ext <;> simp [BinaryQuadForm.comp]

private lemma comp_mul' (f : BinaryQuadForm)
    (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.comp γ).comp δ = f.comp (γ * δ) := by
  ext <;> simp [BinaryQuadForm.comp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem solution :
    Equivalence BinaryQuadForm.ProperlyEquivalent := by
  refine ⟨fun f => ⟨1, comp_one' f⟩, ?_, ?_⟩
  · rintro f g ⟨γ, rfl⟩
    exact ⟨γ⁻¹, by rw [comp_mul', mul_inv_cancel, comp_one']⟩
  · rintro f g h ⟨γ, rfl⟩ ⟨δ, rfl⟩
    exact ⟨γ * δ, (comp_mul' f γ δ).symm⟩
