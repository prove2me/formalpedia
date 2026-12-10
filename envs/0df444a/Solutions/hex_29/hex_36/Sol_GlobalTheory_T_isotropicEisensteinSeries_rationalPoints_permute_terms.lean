-- Prove2me | solution 1 for GlobalTheory.T.isotropicEisensteinSeries_rationalPoints_permute_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:44.555741+00:00
-- url     : https://prove2.me/submissions/7f7a8eae-a9d5-4067-b2ea-2a0780258c8d

import Mathlib
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTe
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_91.hex_b7.Thm_GlobalTheory_ResLine_reps_perm
import Theorems.hex_6e.hex_ab.Thm_GlobalTheory_ResidueEisenstein_reps_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → ∀ T, IsRepsJ σ J X T → (∀ γ ∈ ratPts σ J, ∃ π : T ≃ T, ∀ (i : T) g, h (i.1.1 * (γ * g)) = h ((π i).1.1 * g)) ∧ (∃ i : T, ∀ g, h (i.1.1 * g) = h g) ∧ (∀ γ ∈ (ratPts σ J ⊓ GlobalTheory.StdPar.frameStab σ J X ⊤), ∀ g, h (γ * g) = h g) ∧ ∀ γ : ratPts σ J, ∃! t, t ∈ T ∧ ((γ * t⁻¹ : ratPts σ J) : GAd σ J) ∈ (ratPts σ J ⊓ GlobalTheory.StdPar.frameStab σ J X ⊤) := by
  first | exact @GlobalTheory.ResidueEisenstein.reps_perm | exact GlobalTheory.ResidueEisenstein.reps_perm | (intros; apply GlobalTheory.ResidueEisenstein.reps_perm <;> assumption)
end _root_.GlobalTheory.T
