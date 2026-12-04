-- Prove2me | solution 1 for GlobalTheory.MatchCoord.exists_over_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:16:03.439741+00:00
-- url     : https://prove2.me/submissions/3c5c6ee1-47f3-4a88-9c0c-1208b1532b0d

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_60.hex_e8.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom_of_embedsBy
import Theorems.hex_68.hex_55.Thm_GlobalTheory_MatchCoord_top_le_chart
import Theorems.hex_85.hex_d0.Thm_GlobalTheory_MatchCoord_isSeparated_left
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_MatchCoord_meetsOpens_of_separatesSections
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_isIntegral_left_of_isAbelianScheme_field
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable (P P' : PolAV (Spec (CommRingCat.of F)))
variable {P P'} {x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)}
  {x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A)} {τ : J → P.L.ι → F} {τ' : J → P'.L.ι → F}
namespace GlobalTheory.MatchCoord
theorem _root_.solution (hτ : ∀ j, IsFrameAt (F := F) P.L (x j).left (τ j))
    (hτ' : ∀ j, IsFrameAt (F := F) P'.L (x' j).left (τ' j)) {N : ℕ} {I : Type} (s : I → H0 P.L N)
    (s' : I → H0 P'.L N) (hs : EmbedsBy P.A.hom s) (hs' : EmbedsBy P'.A.hom s')
    (vs : ∀ i j, ∃ c, HasValueAt (F := F) (s i) (x j).left (τ j) c ∧ HasValueAt (F := F) (s' i) (x' j).left (τ' j) c)
    (dense : SeparatesSections (F := F) P.L fun j => (x j).left) : ∃ β : P.A ⟶ P'.A, ∀ j, x j ≫ β = x' j := by
  have := isIntegral_left_of_isAbelianScheme_field P.A P.isAb
  have := isSeparated_left P'
  have hx := meetsOpens_of_separatesSections P dense
  have hf : ∀ j, (x j).left ≫ P.A.hom = (x' j).left ≫ P'.A.hom := fun j => (Over.w (x j)).trans (Over.w (x' j)).symm
  choose c hc hc' using vs
  obtain ⟨β, hβ⟩ := hx.exists_hom_of_embedsBy (x' := fun j => (x' j).left) P.A.hom P'.A.hom hf s s' hs.1 hs'
    fun j => by
      obtain ⟨a, ha⟩ := exists_chart P.isLB ((show Sp F ⟶ _ from (x j).left) (pt F))
      obtain ⟨a', ha'⟩ := exists_chart P'.isLB ((show Sp F ⟶ _ from (x' j).left) (pt F))
      have hb := le_of_mem ha
      have hb' := le_of_mem ha'
      exact ⟨fun _ => a, fun _ => a', top_le_chart hb, top_le_chart hb', τ j a ^ N, τ' j a' ^ N, fun i => c i j,
        pow_ne_zero _ ((hτ j).1 a hb), pow_ne_zero _ ((hτ' j).1 a' hb'), fun i => ⟨hc i j a hb, hc' i j a' hb'⟩⟩
  have hw : β ≫ P'.A.hom = P.A.hom := hx.hom_ext fun j =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P'.A.hom) (hβ j)).trans (hf j).symm)
  exact ⟨Over.homMk β hw, fun j => Over.OverMorphism.ext (hβ j)⟩
end GlobalTheory.MatchCoord
