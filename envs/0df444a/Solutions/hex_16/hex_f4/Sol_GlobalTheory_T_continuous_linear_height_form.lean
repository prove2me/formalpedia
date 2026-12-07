-- Prove2me | solution 1 for GlobalTheory.T.continuous_linear_height_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:48.853849+00:00
-- url     : https://prove2.me/submissions/02f61b8b-f0a8-4505-a82d-de86e1a2ddf3

import Mathlib
import Definitions.hex_d7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLinearHeightForm
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLinearHeightFormStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c6.hex_15.Thm_GlobalTheory_ThK_IsoPhase_phase_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ (x x' : Fin n → E) (w : Fin d₁ → E), ∃ L : Matrix (Fin d) (Fin d) (AE F E) → AF F, Continuous L ∧
      ∀ (y : Fin d₁ → AE F E) (b : AE F E) (g : Matrix (Fin d) (Fin d) (AE F E)), incM F H'.ι *ᵥ y = g *ᵥ incV F H'.y - incV F H'.y - b • incV F H'.x →
        symp (cA σ) (-1 : AE F E) (incM F X.J) (incM F W₁.J) (Matrix.vecMulVec (incV F x') (incV F w)) (Matrix.vecMulVec (incV F x) y) = L g := by
  first | exact @GlobalTheory.ThK.IsoPhase.phase_continuous | exact GlobalTheory.ThK.IsoPhase.phase_continuous | (intros; apply GlobalTheory.ThK.IsoPhase.phase_continuous <;> assumption)
end _root_.GlobalTheory.T
