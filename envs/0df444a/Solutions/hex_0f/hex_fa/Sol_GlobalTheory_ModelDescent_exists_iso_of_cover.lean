-- Prove2me | solution 1 for GlobalTheory.ModelDescent.exists_iso_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:17.462339+00:00
-- url     : https://prove2.me/submissions/ecfc0b17-efd7-4d4a-a55e-952f5908fe60

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
import Theorems.hex_ea.hex_00.Thm_GlobalTheory_ExtUnique_isMonHom_of_isGrpPullback
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.ModelDescent
set_option backward.isDefEq.respectTransparency.types false
namespace GlobalTheory.ModelDescent
theorem _root_.solution {S S' S'' : Scheme.{0}} (b : S' ⟶ S) (i : S'' ⟶ S') [Flat i] [Surjective i]
    [QuasiCompact i] [IsSchemeTheoreticallyDominant i] (A : Over S) [GrpObj A] [IsSeparated A.hom] (H : Over S')
    [GrpObj H] [Flat H.hom] (H' : Over S'') [GrpObj H'] (j : H'.left ⟶ H.left) (ψ : H.left ⟶ A.left)
    (hj : IsGrpPullback H' H i j) (h : IsGrpPullback H' A (i ≫ b) (j ≫ ψ)) (w : ψ ≫ A.hom = H.hom ≫ b) :
    ∃ e : H ≅ (Over.pullback b).obj A, IsMonHom e.hom := by
  let u : H ⟶ (Over.pullback b).obj A := Over.homMk (pullback.lift ψ H.hom w) (pullback.lift_snd _ _ _)
  have hu : u.left ≫ pullback.fst A.hom b = ψ := pullback.lift_fst _ _ _
  have hs : IsSeparated ((Over.pullback b).obj A).hom := by
    change IsSeparated (pullback.snd A.hom b)
    infer_instance
  have h₁ : IsGrpPullback H' ((Over.pullback b).obj A) i (j ≫ u.left) :=
    (isGrpPullback_pullback A b).cancel (h.congr rfl (by rw [Category.assoc, hu]))
      (by rw [Category.assoc, Over.w]; exact hj.1.w)
  have h₂ : IsMonHom u :=
    ExtUnique.isMonHom_of_isGrpPullback hj h₁ (𝟙 _) u (by rw [Over.id_left, Category.id_comp])
  have h₃ : IsPullback j (𝟙 _) u.left (j ≫ u.left) := by
    refine IsPullback.of_bot ?_ (Category.id_comp _).symm h₁.1
    rw [Category.id_comp, Over.w]
    exact hj.1
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (j ≫ u.left) :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h₁.1.flip ‹_›,
      MorphismProperty.of_isPullback (P := @Flat) h₁.1.flip ‹_›⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h₁.1.flip ‹_›⟩
  have h₄ : IsIso u.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{0}) h₃.flip hq
      (MorphismProperty.isomorphisms.infer_property _)
  have h₅ : IsIso ((Over.forget _).map u) := h₄
  have h₆ : IsIso u := isIso_of_reflects_iso u (Over.forget _)
  exact ⟨asIso u, h₂⟩
end GlobalTheory.ModelDescent
