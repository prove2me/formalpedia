-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:18.541745+00:00
-- url     : https://prove2.me/submissions/0925fbe8-4761-4b52-b91c-fb27605be250

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_f6.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_sep_poly
import Theorems.hex_57.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_commute_scal
import Theorems.hex_1c.hex_42.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sandwich_eval__mem_opRing_7743b32dd892
import Theorems.hex_15.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sandwich_eval__apply_of_eigen_86e5baf5e9b1
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open Polynomial
variable {E : Type} [Field E] [NumberField E] {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V]
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω) (w : 𝓞 E) :
    ∃ T ∈ opRing ρ σ, ∃ x : 𝓞 E, x ≠ 0 ∧ (ρ w - scal V σ w) * T = 0 ∧
      ∀ v, ρ w v = σ w • v → T v = σ x • v := by
  obtain ⟨f, hm, hr, hd⟩ := exists_sep_poly w
  have hroot : (f.map (algebraMap ℤ (𝓞 E))).IsRoot w := by
    rw [IsRoot.def, eval_map_algebraMap]; exact hr
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.2 hroot
  refine ⟨eval₂ (scal V σ) (ρ w) h, eval₂_mem_opRing ρ σ w h, eval w h, ?_, ?_, ?_⟩
  · intro h0
    apply hd
    have e1 : eval w (derivative (f.map (algebraMap ℤ (𝓞 E)))) = eval w h := by
      rw [hh]; simp [derivative_mul]
    rw [derivative_map, eval_map_algebraMap] at e1
    rw [e1, h0]
  · have e2 : eval₂ (scal V σ) (ρ w) (f.map (algebraMap ℤ (𝓞 E))) = 0 := by
      rw [eval₂_map, RingHom.ext_int ((scal V σ).comp (algebraMap ℤ (𝓞 E))) (ρ.comp (algebraMap ℤ (𝓞 E))),
        ← hom_eval₂]
      have : eval₂ (algebraMap ℤ (𝓞 E)) w f = 0 := hr
      rw [this, map_zero]
    rw [hh, eval₂_mul_noncomm _ _ fun k => commute_scal σ _ _] at e2
    simpa [eval₂_sub] using e2
  · intro v hv
    exact eval₂_apply_of_eigen ρ σ w hv h
end GlobalTheory.CompanionTheory.Ar.Sandwich
