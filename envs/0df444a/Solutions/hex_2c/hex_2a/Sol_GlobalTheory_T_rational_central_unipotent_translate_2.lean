-- Prove2me | solution 2 for GlobalTheory.T.rational_central_unipotent_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:44.279786+00:00
-- url     : https://prove2.me/submissions/d52d6bb9-1018-4af3-ab81-6c69e4835818

import Mathlib
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_c3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslateStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_b4.Thm_GlobalTheory_ThK_UnipDom_RatCentral_exists_rat_translate_coC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ q : F, ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ ∀ u ∈ unip σ W H', coA σ W.J H' (γ * u) = coA σ W.J H' u ∧ coC σ W.J H' (γ * u) = algebraMap (AF F) (AE F E) (algebraMap F (AF F) q) + coC σ W.J H' u := by
  first | exact @GlobalTheory.ThK.UnipDom.RatCentral.exists_rat_translate_coC | exact GlobalTheory.ThK.UnipDom.RatCentral.exists_rat_translate_coC | (intros; apply GlobalTheory.ThK.UnipDom.RatCentral.exists_rat_translate_coC <;> assumption)
end _root_.GlobalTheory.T
