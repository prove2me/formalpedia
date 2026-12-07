-- Prove2me | solution 2 for GlobalTheory.T.unipotent_central_coordinate_determined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:13.045333+00:00
-- url     : https://prove2.me/submissions/9cd8c344-6e80-4152-bbbe-6c126a136b98

import Mathlib
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDeterminedStatement
import Theorems.hex_7c.hex_a3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_coC_sub_conj_eq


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ g : (Fin d₁ → AE F E) → AE F E, Continuous g ∧ ∀ u ∈ unip σ W H', coC σ W.J H' u - cA σ (coC σ W.J H' u) = g (coA σ W.J H' u) := by
  first | exact @GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq | exact GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq | (intros; apply GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq <;> assumption)
end _root_.GlobalTheory.T
