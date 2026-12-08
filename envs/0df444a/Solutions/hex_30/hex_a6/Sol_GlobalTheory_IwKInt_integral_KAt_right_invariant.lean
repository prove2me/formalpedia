-- Prove2me | solution 1 for GlobalTheory.IwKInt.integral_KAt_right_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:08:02.363554+00:00
-- url     : https://prove2.me/submissions/1afacc5d-2b0c-4a0b-9498-b44bfd04403e

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_3f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHaarMeasureNormal
import Definitions.hex_6d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicative
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulusStatement
import Definitions.hex_1f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIff
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_IwKInt_integral_KAt_mul
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IwKInt
open GlobalTheory.ThK.ConeEuler GlobalTheory.IwLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IwKInt
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))), μK.IsHaarMeasure → ∀ f : UA σ G.V'.J → ℂ,
      (∃ U ∈ 𝓝 (1 : UA σ G.V'.J), ∀ g ∈ UAt σ G.V' (evFin F v), ∀ x ∈ U, x ∈ UAt σ G.V' (evFin F v) → f (g * x) = f g) →
      (∀ u ∈ unip σ G.V' H, u ∈ UAt σ G.V' (evFin F v) → ∀ g ∈ UAt σ G.V' (evFin F v), f (u * g) = f g) →
      (∀ t g₀ m, IsLevi H t g₀ m → m ∈ UAt σ G.V' (evFin F v) → g₀ ∈ UAt σ G₁.V' (evFin F v) →
        ∀ g ∈ UAt σ G.V' (evFin F v), f (m * g) = ((absE F E t : ℝ) : ℂ) ^ (b + 1) * f g) →
      ∀ g ∈ UAt σ G.V' (evFin F v), ∫ k, f (k.1 * g) ∂μK = ∫ k, f k.1 ∂μK := by
  intro _ F E _ _ _ _ _ σ B a b G G₁ H H' hC K hK X om om' om₁ om₁' hT hT₁ v μK hμ f hsm hu hlev g hg
  exact integral_KAt_mul hT.base hT.geo.hV' hT₁.geo.hV' hC.hH hK v μK f hsm hu hlev hg
end GlobalTheory.IwKInt
