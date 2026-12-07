-- Prove2me | solution 1 for GlobalTheory.T.levi_unipotent_measure_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:40.756094+00:00
-- url     : https://prove2.me/submissions/51acf8f8-19e4-4d7f-8061-1f431fdc520a

import Mathlib
import Definitions.hex_6b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentMeasureFormula
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentMeasureFormulaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9a.hex_50.Thm_GlobalTheory_LeviConjHaar_lintegral_conj_levi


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ m : (AE F E)ˣ → UA σ G₁.V.J → UA σ G.V.J, (∀ l g₀, IsLevi H l g₀ (m l g₀)) →
    ∀ μN : Measure (unip σ G.V H), μN.IsHaarMeasure →
    ∀ γ ∈ ratU σ G₁.V.J, ∀ f : UA σ G.V.J → ENNReal, Measurable f →
      ∫⁻ n, f (n.1 * m 1 γ) ∂μN = ∫⁻ n, f (m 1 γ * n.1) ∂μN := by
  first | exact @GlobalTheory.LeviConjHaar.lintegral_conj_levi | exact GlobalTheory.LeviConjHaar.lintegral_conj_levi | (intros; apply GlobalTheory.LeviConjHaar.lintegral_conj_levi <;> assumption)
end _root_.GlobalTheory.T
