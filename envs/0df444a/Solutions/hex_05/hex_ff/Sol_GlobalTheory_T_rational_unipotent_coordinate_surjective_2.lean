-- Prove2me | solution 2 for GlobalTheory.T.rational_unipotent_coordinate_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:50.537726+00:00
-- url     : https://prove2.me/submissions/3ba12b0e-7b65-4841-8dde-817ba6002b78

import Mathlib
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjectiveStatement
import Theorems.hex_9b.hex_fc.Thm_GlobalTheory_ThK_UnipDom_RatPt_exists_unip_rat_coA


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ α : Fin d₁ → E, ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ coA σ W.J H' γ = fun j => inclR (F := F) (AF F) (α j) := by
  first | exact @GlobalTheory.ThK.UnipDom.RatPt.exists_unip_rat_coA | exact GlobalTheory.ThK.UnipDom.RatPt.exists_unip_rat_coA | (intros; apply GlobalTheory.ThK.UnipDom.RatPt.exists_unip_rat_coA <;> assumption)
end _root_.GlobalTheory.T
