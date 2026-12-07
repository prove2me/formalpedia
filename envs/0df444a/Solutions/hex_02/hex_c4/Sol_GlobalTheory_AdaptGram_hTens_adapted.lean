-- Prove2me | solution 1 for GlobalTheory.AdaptGram.hTens_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:45:53.486699+00:00
-- url     : https://prove2.me/submissions/45199021-77c9-404e-aa74-5ff525ec4026

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensAdapted
import Theorems.hex_dd.hex_af.Thm_GlobalTheory_AdaptGram_incM_gram
import Theorems.hex_61.hex_3a.Thm_GlobalTheory_ThK_Adapt_hTens_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.AdaptGram
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdaptGram
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    {n d n₁ d₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (H : Plane E n n₁) (H' : Plane E d d₁) (i₀ i₁ j₀ j₁ : ℕ), H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ g g' : Matrix (Fin n₁) (Fin d₁) (AE F E),
      hTens (cA σ) (incM F X.J) (incM F W.J) (incM F H.ι * g * (incM F H'.ι)ᵀ) (incM F H.ι * g' * (incM F H'.ι)ᵀ) =
        hTens (cA σ) (incM F X₁.J) (incM F W₁.J) g g' := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ H H' i₀ i₁ j₀ j₁ hH hH' g g'
  rw [GlobalTheory.ThK.Adapt.hTens_mul, incM_gram, incM_gram, hH.gram, hH'.gram]
end GlobalTheory.AdaptGram
