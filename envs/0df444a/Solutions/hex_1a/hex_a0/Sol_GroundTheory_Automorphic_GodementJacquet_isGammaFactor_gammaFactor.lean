-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.isGammaFactor_gammaFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:52:11.597944+00:00
-- url     : https://prove2.me/submissions/fb214c38-7081-4773-86a7-58d63465489b

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_d2.hex_be.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_of_isHaarMeasure
import Theorems.hex_84.hex_e2.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_unique
import Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique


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
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [π.IsIrreducible] (hπ : IsAdmissible π)
    {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure] {ψ : AddChar F Circle} {γ : RatFunc ℂ}
    (hγ : IsGammaFactor F π μ ψ γ) : IsGammaFactor F π μ ψ (gammaFactor F π ψ) := by
  classical
  have hH : IsGammaFactor F π (Measure.haar : Measure (GL (Fin n) F)) ψ γ :=
    hγ.of_isHaarMeasure
  have hex : ∃ γ : RatFunc ℂ, IsGammaFactor F π (Measure.haar : Measure (GL (Fin n) F)) ψ γ :=
    ⟨γ, hH⟩
  have hg : gammaFactor F π ψ = γ := by
    rw [gammaFactor, dif_pos hex]
    exact IsGammaFactor.unique hπ hex.choose_spec hH
  rw [hg]
  exact hγ
end GroundTheory.Automorphic.GodementJacquet
