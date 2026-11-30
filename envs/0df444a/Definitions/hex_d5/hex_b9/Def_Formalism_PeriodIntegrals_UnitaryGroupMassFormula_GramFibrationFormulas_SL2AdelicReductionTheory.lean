-- Prove2me | Definitions.hex_d5.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SL2AdelicReductionTheory
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SL2AdelicReductionTheory
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:30:22.185499+00:00
-- url     : https://prove2.me/theorems/d5b960ee-ee95-5339-b4ee-a40e155a4f2e
-- title:
--   SL2 Adelic Reduction Theory
-- statement:
--   Definitions and structural lemmas for SL2 Adelic Reduction Theory, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramFibrationFormulas/SL2AdelicReductionTheory.lean

import Definitions.hex_4a.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_IsGoodV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
namespace PI.GramFibrationFormulas
def rationalSL2 (F : Type) [Field F] [NumberField F] : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (AF F)) :=
  (Matrix.SpecialLinearGroup.map (algebraMap F (AF F))).range
def SL2AdelicReductionTheory : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∃ (ω : Set (AF F)) (C : Set (Matrix.SpecialLinearGroup (Fin 2) (AF F))) (t₀ : ℝ),
      IsCompact ω ∧ IsCompact C ∧ 0 < t₀ ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) (AF F), ∃ γ ∈ rationalSL2 F, ∃ y ∈ ω, ∃ T : ℝ, t₀ ≤ T ∧
        ∃ a a' : Ainf F, (∀ w, a w * a' w = 1 ∧ ‖a w‖ = T) ∧ ∃ c ∈ C,
          ((γ * g : Matrix.SpecialLinearGroup (Fin 2) (AF F)) : Matrix (Fin 2) (Fin 2) (AF F)) =
            !![1, y; 0, 1] * !![pairA F a 1, 0; 0, pairA F a' 1] * (c : Matrix (Fin 2) (Fin 2) (AF F))) ∧
    letI : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 2) (AF F)) := borel _
    ∃ μ : Measure (Matrix.SpecialLinearGroup (Fin 2) (AF F)), μ.IsHaarMeasure ∧
      ∃ 𝓕, IsFundamentalDomain (rationalSL2 F) 𝓕 μ ∧ μ 𝓕 < ⊤
end PI.GramFibrationFormulas


