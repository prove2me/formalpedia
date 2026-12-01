-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:34:40.821154+00:00
-- url     : https://prove2.me/submissions/73165801-630f-4680-8e71-a5492c279b52

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (f : BinaryQuadForm)
    (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.comp γ).comp δ = f.comp (γ * δ) := by
  ext <;> simp [BinaryQuadForm.comp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
