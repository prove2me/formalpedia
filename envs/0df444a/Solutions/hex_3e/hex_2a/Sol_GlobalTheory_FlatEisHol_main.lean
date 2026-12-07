-- Prove2me | solution 1 for GlobalTheory.FlatEisHol.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:50:07.039477+00:00
-- url     : https://prove2.me/submissions/25318021-3a2a-4df3-820f-d9dfb860fd06

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_a8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetConvolutionContinuation
import Theorems.hex_e7.hex_4a.Thm_GlobalTheory_FlatEisHol_analyticOnNhd_cosetSum_npow
import Theorems.hex_8f.hex_cd.Thm_GlobalTheory_Doubling_hgtOf_pos
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
namespace GlobalTheory.FlatEisHol
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (W₂ : Spc F E (n + n)) (K₂ : Subgroup (UA σ W₂.J)) (φ₀ : UA σ W₂.J → ℂ) (s₂ : ℂ) (σ₀ : ℝ),
    (∀ s : ℂ, σ₀ < s.re → ∀ g, GlobalTheory.Eis.CosetConv (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J)
      (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K₂ φ₀ s₂ s) g) →
    ∀ g, AnalyticOnNhd ℂ (fun s => GlobalTheory.Eis.cosetSum (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J)
      (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K₂ φ₀ s₂ s) g) {s : ℂ | σ₀ < s.re} := by
  intro F E _ _ _ _ _ σ n W₂ K₂ φ₀ s₂ σ₀ hc g
  exact GlobalTheory.FlatEisHol.analyticOnNhd_cosetSum_npow _ _ φ₀ _ (fun x => GlobalTheory.Doubling.hgtOf_pos x) s₂ σ₀ hc g
end GlobalTheory.FlatEisHol
