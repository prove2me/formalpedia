-- Prove2me | solution 1 for GlobalTheory.LevelCover.exists_clopen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:38:51.277028+00:00
-- url     : https://prove2.me/submissions/3e2db197-8114-4d0d-bc68-71e4dfd37989

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Theorems.hex_24.hex_57.Thm_GlobalTheory_GrpTangent_finiteEtale_mulN_torsion
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_49.hex_03.Thm_GlobalTheory_LatticeTorsion_existsUnique_torsion
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dd.hex_23.Thm_P2M_GlobalTheory_isClosedImmersion_equalizer___of_isSeparated_bdcf708e7a7d
import Theorems.hex_15.hex_dc.Thm_P2M_GlobalTheory_isOpenImmersion_equalizer___of_unramified_d71f398b7582
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_26.hex_6d.Thm_P2M_GlobalTheory_range_subset_range_equalizer___aeb7241b0453
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.LevelCover
variable {S : Scheme.{0}}
namespace GlobalTheory.LevelCover
theorem _root_.solution (G : Over S) [GrpObj G] (hG : IsAbelianScheme G) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    {T : Over S} (x y : T ⟶ G) (hx : x ^ n = 1) (hy : y ^ n = 1) :
    ∃ U : T.left.Opens, IsClosed (U : Set T.left) ∧
      ∀ (T' : Over S) (h : T' ⟶ T), h ≫ x = h ≫ y ↔ Set.range h.left ⊆ U := by
  have := hG.comm
  obtain ⟨-, hfin, het⟩ := GrpTangent.finiteEtale_mulN_torsion G hn
  obtain ⟨a, ha, -⟩ := LatticeTorsion.existsUnique_torsion G n x hx
  obtain ⟨b, hb, -⟩ := LatticeTorsion.existsUnique_torsion G n y hy
  have hab : a.left ≫ (torsion G n).hom = b.left ≫ (torsion G n).hom := by rw [Over.w, Over.w]
  have o := isOpenImmersion_equalizer_ι_of_unramified _ hab
  have c := isClosedImmersion_equalizer_ι_of_isSeparated _ hab
  refine ⟨(equalizer.ι a.left b.left).opensRange,
    (equalizer.ι a.left b.left).isClosedEmbedding.isClosed_range, fun T' h => ⟨fun e => ?_, fun e => ?_⟩⟩
  · refine range_subset_range_equalizer_ι _ ?_
    have hh : (h ≫ x) ^ n = 1 := by rw [← MonObj.comp_pow, hx, MonObj.comp_one]
    have := (LatticeTorsion.existsUnique_torsion G n (h ≫ x) hh).unique (y₁ := h ≫ a) (y₂ := h ≫ b)
      (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb, e])
    exact congrArg (·.left) this
  · have : h ≫ a = h ≫ b := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left, ← IsOpenImmersion.lift_fac (equalizer.ι a.left b.left) h.left e,
        Category.assoc, Category.assoc, equalizer.condition]
    rw [← ha, ← hb, ← Category.assoc, this, Category.assoc]
end GlobalTheory.LevelCover
