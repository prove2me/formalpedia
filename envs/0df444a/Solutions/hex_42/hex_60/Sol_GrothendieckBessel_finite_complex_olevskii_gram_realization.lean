-- Prove2me | solution 1 for GrothendieckBessel.finite_complex_olevskii_gram_realization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:27:50.281516+00:00
-- url     : https://prove2.me/submissions/457a6b8c-6b74-4521-9cd5-f6500b8b73b9

import Definitions.hex_f9.hex_b1.Def_Lean_Code_Conventions
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Theorems.hex_37.hex_17.Thm_GrothendieckBessel_FiniteHermitianPositiveContraction_toComplexLoewner
import Theorems.hex_ed.hex_5f.Thm_OlevskiiGram_finiteComplexDecomposition
import Theorems.hex_d0.hex_78.Thm_OlevskiiGram_hasRealConvexDecomposition
import Theorems.hex_b9.hex_60.Thm_OlevskiiGram_stepFunctionRealizationOnUnitInterval


set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {F : Type*} [Fintype F] [Nonempty F]
    (h : F → F → ℂ)
    (hh : FiniteHermitianPositiveContraction h) :
    ∃ a : F → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (a j) (μOn unitInterval)) ∧
        (∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1) ∧
          (∀ j k, l2InnerOn unitInterval (a j) (a k) = h j k) := by
  classical
  have hHerm : OlevskiiGram.ComplexHermitian h := hh.1
  have hLoewner : OlevskiiGram.ComplexLoewnerBetweenZeroAndOne h :=
    hh.toComplexLoewner
  rcases OlevskiiGram.finiteComplexDecomposition h
      (OlevskiiGram.hasRealConvexDecomposition (Sum F F)) hHerm hLoewner with
    ⟨m, hm, p, ζ, hp, hpsum, hζ, hentry⟩
  rcases OlevskiiGram.stepFunctionRealizationOnUnitInterval hm p ζ hp hpsum hζ with
    ⟨a, haMeas, haBound, haMoment⟩
  refine ⟨a, haMeas, ?_, ?_⟩
  · intro j t _ht
    exact haBound j t
  · intro j k
    unfold l2InnerOn μOn
    change (∫ t in Set.Icc (0 : ℝ) 1, a j t * star (a k t)) = h j k
    rw [haMoment j k]
    exact (hentry j k).symm
end GrothendieckBessel
