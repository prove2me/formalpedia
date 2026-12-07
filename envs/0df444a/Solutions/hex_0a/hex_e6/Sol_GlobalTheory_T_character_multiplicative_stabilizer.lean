-- Prove2me | solution 1 for GlobalTheory.T.character_multiplicative_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:21.70207+00:00
-- url     : https://prove2.me/submissions/726b124c-e9a8-4572-b207-e0ff3d5940a1

import Mathlib
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_27.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizerStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_16.hex_ee.Thm_GlobalTheory_UnipComm_char_trivial_unip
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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d : ℕ) (W : Spc F E d)
    (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r' s' r₁ s₁ : ℕ), B.IsGood σ → W.IsSkew σ B r' s' → W₁.IsSkew σ B r₁ s₁ →
      H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ c : UA σ W.J → ℂ,
        (∀ g ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', ∀ h ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', c (g * h) = c g * c h) → c 1 = 1 →
        ∀ u ∈ unip σ W H', c u = 1 := by
  first | exact @GlobalTheory.UnipComm.char_trivial_unip | exact GlobalTheory.UnipComm.char_trivial_unip | (intros; apply GlobalTheory.UnipComm.char_trivial_unip <;> assumption)
end _root_.GlobalTheory.T
