-- Prove2me | solution 1 for GlobalTheory.T.levi_conjugation_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:51.283391+00:00
-- url     : https://prove2.me/submissions/767f6996-d8c0-4c2d-aab8-28a8c44d3acf

import Mathlib
import Definitions.hex_d6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaar
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_79.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaarStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_82.hex_8c.Thm_GlobalTheory_UnipConj_lintegral_conj_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (μN : Measure (unip σ G.V H)), μN.IsHaarMeasure →
    ∀ (l : (AE F E)ˣ) (g₀ : UA σ G₁.V.J) (h : UA σ G.V.J), IsLevi H l g₀ h →
    ∀ f : UA σ G.V.J → ℝ≥0∞, Measurable f →
      ∫⁻ n, f (h * n.1 * h⁻¹) ∂μN = ((absE F E l : ℝ≥0∞) ^ (b + 1))⁻¹ * ∫⁻ n, f n.1 ∂μN := by
  first | exact @GlobalTheory.UnipConj.lintegral_conj_levi | exact GlobalTheory.UnipConj.lintegral_conj_levi | (intros; apply GlobalTheory.UnipConj.lintegral_conj_levi <;> assumption)
end _root_.GlobalTheory.T
