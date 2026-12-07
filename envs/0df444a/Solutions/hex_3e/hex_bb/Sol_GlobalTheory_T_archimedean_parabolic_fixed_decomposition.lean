-- Prove2me | solution 1 for GlobalTheory.T.archimedean_parabolic_fixed_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:07.755573+00:00
-- url     : https://prove2.me/submissions/1641addb-7214-492f-b370-e0cb2aa975a9

import Mathlib
import Definitions.hex_54.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecomposition
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecompositionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c0.hex_40.Thm_GlobalTheory_ThK_LemF_stab_eq_unip_mul_levi_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ →
    ∀ p ∈ UAt σ X (evI F), mat p *ᵥ incV F H.x = incV F H.x →
    ∃ n ∈ unip σ X H, n ∈ UAt σ X (evI F) ∧ ∃ g₀ : UA σ X₁.J, g₀ ∈ UAt σ X₁ (evI F) ∧
      ∃ g' : UA σ X.J, IsLevi H 1 g₀ g' ∧ g' ∈ UAt σ X (evI F) ∧ p = n * g' := by
  first | exact @GlobalTheory.ThK.LemF.stab_eq_unip_mul_levi_inf | exact GlobalTheory.ThK.LemF.stab_eq_unip_mul_levi_inf | (intros; apply GlobalTheory.ThK.LemF.stab_eq_unip_mul_levi_inf <;> assumption)
end _root_.GlobalTheory.T
