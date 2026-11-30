-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:02.268532+00:00
-- url     : https://prove2.me/submissions/f4bc2b3e-e267-42b5-a62c-9d844bf25019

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
import Theorems.hex_57.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_commute_scal
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_commute_opRing
import Theorems.hex_12.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_factor
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω) (W : Finset (𝓞 E)) :
    ∃ T ∈ opRing ρ σ, ∃ x : 𝓞 E, x ≠ 0 ∧ (∀ w ∈ W, (ρ w - scal V σ w) * T = 0) ∧
      ∀ v ∈ eigSp ρ σ, T v = σ x • v := by
  classical
  have heig : ∀ v ∈ eigSp ρ σ, ∀ a, ρ a v = σ a • v := by
    intro v hv a
    have := (Submodule.mem_iInf _).1 hv a
    simpa [sub_eq_zero] using this
  induction W using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, 1, one_ne_zero, by simp, by simp⟩
  | insert a W _ ih =>
    obtain ⟨T, hT, x, hx, h1, h2⟩ := ih
    obtain ⟨Ta, hTa, xa, hxa, h3, h4⟩ := exists_factor ρ σ a
    refine ⟨Ta * T, Subring.mul_mem _ hTa hT, xa * x, mul_ne_zero hxa hx, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [← _root_.mul_assoc, h3, zero_mul]
      · have hc : Commute (ρ w - scal V σ w) Ta :=
          ((commute_opRing hTa w).sub_right (commute_scal σ w Ta).symm).symm
        rw [← _root_.mul_assoc, hc.eq, _root_.mul_assoc, h1 w hw, mul_zero]
    · intro v hv
      rw [Module.End.mul_apply, h2 v hv, map_smul, h4 v (heig v hv a), map_mul, mul_comm, mul_smul]
end GlobalTheory.CompanionTheory.Ar.Sandwich
