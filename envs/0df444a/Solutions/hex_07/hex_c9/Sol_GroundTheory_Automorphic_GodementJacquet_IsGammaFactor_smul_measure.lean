-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.smul_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:23:01.999121+00:00
-- url     : https://prove2.me/submissions/4356d9cb-81d4-4962-8804-478fb70dfc1e

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
omit [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsGammaFactor
theorem _root_.solution {μ : Measure (GL (Fin n) F)} {ψ : AddChar F Circle}
    {γ : RatFunc ℂ} (h : IsGammaFactor F π μ ψ γ) (c : ℝ≥0) : IsGammaFactor F π (c • μ) ψ γ := by
  intro Φ hΦ v ℓ hℓ
  refine ((h Φ hΦ v ℓ hℓ).const_mul ((c : ℝ) : ℂ)).congr ⟨0, fun s _ => ?_⟩ ⟨0, fun s _ => ?_⟩
  · rw [zetaIntegral, zetaIntegral, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
  · rw [zetaIntegral, zetaIntegral, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
end IsGammaFactor
end GroundTheory.Automorphic.GodementJacquet
