-- Prove2me | solution 1 for GlobalTheory.veryAmpleBy_descends_countable_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:10:39.038811+00:00
-- url     : https://prove2.me/submissions/6a32bf5d-a7f2-4ba2-99b2-4f7119530017

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCountableLocalPidSubring
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_db.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetIsProjOverDescends
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RingHomFlatCodescendsAlongFaithfullyFlat
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_VeryAmpleByDescendsCountableSubring
import Theorems.hex_a4.hex_d4.Thm_GlobalTheory_exists_finset_isPullback_toImage_baseChange
import Theorems.hex_76.hex_07.Thm_GlobalTheory_GenSpread_lbIso_pull_pull
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_4f.hex_f2.Thm_GlobalTheory_ProjSpace_lbIso_pullback_O1_toProj
import Theorems.hex_aa.hex_86.Thm_GlobalTheory_ProjSpace_toProj_baseChange
import Theorems.hex_d2.hex_64.Thm_GlobalTheory_ProjSpace_veryAmpleBy_secPull_coord
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_exists_countable_local_pid_subring
import Theorems.hex_bd.hex_c7.Thm_GlobalTheory_flat_descendsAlong_fpqc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
open ProjSpace
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R] (X : Scheme.{0}) (f : X ⟶ Sp R) [Flat f] (H : LB X) (m : ℕ) (s : Fin (m + 1) → H.Sec) (S : Set R), H.IsLB → VeryAmpleBy f H s → S.Countable → ∃ (R₀ : Subring R) (_ : IsLocalRing R₀) (_ : IsPrincipalIdealRing R₀) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Sp R₀) (π : X ⟶ X₀) (H₀ : LB X₀) (s₀ : Fin (m + 1) → H₀.Sec), Countable R₀ ∧ S ⊆ R₀ ∧ IsLocalHom R₀.subtype ∧ Module.FaithfullyFlat R₀ R ∧ IsPullback π f f₀ (spMap R₀.subtype) ∧ Flat f₀ ∧ H₀.IsLB ∧ VeryAmpleBy f₀ H₀ s₀ ∧ LBIso H (H₀.pull π) := by
  intro R _ _ _ _ X f hf H m s S hH hs hS
  obtain ⟨hs, he⟩ := (veryAmpleBy_iff f s).1 hs
  obtain ⟨c, hc⟩ := exists_finset_isPullback_toImage_baseChange R (toProj f s hs)
  obtain ⟨R₀, i₁, i₂, h₁, h₂, h₃, h₄⟩ := GlobalTheory.exists_countable_local_pid_subring R (S ∪ c) (hS.union c.countable_toSet)
  have hp := hc R₀ (Set.subset_union_right.trans h₂)
  rw [toProj_str] at hp
  have hσ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (spMap R₀.subtype) := by
    have h : RingHom.FaithfullyFlat (CommRingCat.ofHom R₀.subtype).hom :=
      RingHom.faithfullyFlat_algebraMap_iff.2 h₄
    rw [← flat_and_surjective_SpecMap_iff] at h
    exact ⟨⟨h.2, h.1⟩, inferInstance⟩
  have := flat_descendsAlong_fpqc
  have hL := O1_isLB R₀ m
  refine ⟨R₀, i₁, i₂, _, _, _, _, _, h₁, Set.subset_union_left.trans h₂, h₃, h₄, hp,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat) hp.flip hσ hf,
    LB.isLB_pull hL _, veryAmpleBy_secPull_coord _, ?_⟩
  refine LBIso.trans hH (LB.isLB_pull hL _) (LB.isLB_pull (LB.isLB_pull hL _) _)
    (lbIso_pullback_O1_toProj (f ≫ spMap R₀.subtype) s hs).symm (GenSpread.lbIso_pull_pull hL _ ?_)
  rw [Scheme.Hom.toImage_imageι, toProj_baseChange]
end GlobalTheory
