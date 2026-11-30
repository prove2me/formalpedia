-- Prove2me | solution 1 for NCFactorClosure607.Circuits.circuit_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:08:48.617591+00:00
-- url     : https://prove2.me/submissions/12b26393-8635-4fac-a9d1-cebc30f55c18

import Mathlib
import Theorems.hex_38.hex_71.Thm_NCFactorClosure607_Circuits_Aux_cofactorMap_eq_subst
import Theorems.hex_20.hex_47.Thm_NCFactorClosure607_Circuits_Aux_extractRight_correct

universe u v

open NCFactorClosure607.Circuits

theorem solution :
    (∀ (F : Type u) [Field F] (X : Type v) (data : CofactorData F X),
        1 ≤ data.b → data.c ≠ 0 →
        ∀ P : FreeAlgebra F X,
          data.cofactorMap P =
            algebraMap F (FreeAlgebra F X) data.c⁻¹ *
              data.substMatrix P none (some (Fin.last data.b))) ∧
    (∃ K : ℕ, ∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X)
        (data : CofactorData F X),
        C.WellFormed → 1 ≤ data.b → data.c ≠ 0 →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = data.cofactorMap C.eval ∧
          (extractRight C data).size ≤ K * C.size * data.b ^ 3 ∧
          (extractRight C data).synDeg ≤ C.synDeg) ∧
    (∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X) (data : CofactorData F X),
        C.WellFormed → data.b = 0 → data.c ≠ 0 →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = algebraMap F (FreeAlgebra F X) data.c⁻¹ * C.eval ∧
          (extractRight C data).size = C.size + 2 ∧
          (extractRight C data).synDeg ≤ C.synDeg) := by
  obtain ⟨⟨K, hK⟩, h0⟩ := Aux.extractRight_correct.{u, v}
  refine ⟨fun F _ X data hb _ P => Aux.cofactorMap_eq_subst data hb P, ⟨K, ?_⟩, ?_⟩
  · intro F _ X C data hC hb _
    obtain ⟨h1, h2, h3, h4⟩ := hK F X C data hC hb
    exact ⟨h1, by rw [h2, Aux.cofactorMap_eq_subst data hb], h3, h4⟩
  · intro F _ X C data hC hb _
    exact h0 F X C data hC hb
