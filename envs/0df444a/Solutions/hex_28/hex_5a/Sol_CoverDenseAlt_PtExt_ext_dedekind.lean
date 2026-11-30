-- Prove2me | solution 1 for CoverDenseAlt.PtExt.ext_dedekind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:06:55.871133+00:00
-- url     : https://prove2.me/submissions/882218c6-c97c-4cc9-9f97-eb8dcfbcae3d

import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Definitions.hex_65.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModelStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_fa.hex_4d.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsIntegralPointWithCoordinates
import Theorems.hex_49.hex_7d.Thm_CoverDenseAlt_PtExt_local_ext
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt
open CoverDenseAlt.PtExt
variable {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
namespace CoverDenseAlt.PtExt
theorem _root_.solution {Y : Scheme.{0}} (s : Y ⟶ Spec (CommRingCat.of ℤ)) [IsProper s] (zL : Sp L ⟶ Y) :
    ∃ z : Sp R ⟶ Y, spMap (algebraMap R L) ≫ z = zL := by
  choose W h hz hξ using fun x : Sp R => local_ext s zL x
  let gp : Sp L ⟶ Sp R := spMap (algebraMap R L)
  have hpt : ∀ y : Sp L, ∀ q : Sp R, gp y ⤳ q := by
    intro y q
    have h0 : (gp y).asIdeal = ⊥ := by
      have : y.asIdeal.IsPrime := PrimeSpectrum.isPrime y
      change Ideal.comap (algebraMap R L) y.asIdeal = ⊥
      rw [(Ideal.eq_bot_of_prime y.asIdeal), Ideal.comap_bot_of_injective _ (IsFractionRing.injective R L)]
    exact (PrimeSpectrum.le_iff_specializes _ _).1 (by
      change (gp y).asIdeal ≤ q.asIdeal
      rw [h0]; exact bot_le)
  have hd : IsDominant gp := ⟨fun q => by
    have := specializes_iff_mem_closure.1 (hpt (IsLocalRing.closedPoint L) q)
    exact closure_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (f := gp) _)) this⟩
  have hx : ∀ z, ∃ x : Sp L ⟶ (W z).toScheme, x ≫ (W z).ι = gp := fun z =>
    ⟨_, IsOpenImmersion.lift_fac (W z).ι gp (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (hpt y z).mem_open (W z).2 (hz z))⟩
  choose x hx using hx
  have hW : TopologicalSpace.IsOpenCover W :=
    top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hz z⟩
  let 𝒰 := (Sp R).openCoverOfIsOpenCover W hW
  have hc : ∀ a b, pullback.fst (W a).ι (W b).ι ≫ h a = pullback.snd (W a).ι (W b).ι ≫ h b := by
    intro a b
    let m : Sp L ⟶ pullback (W a).ι (W b).ι := pullback.lift (x a) (x b) ((hx a).trans (hx b).symm)
    have e : m ≫ pullback.fst _ _ ≫ (W a).ι = gp := by rw [pullback.lift_fst_assoc, hx]
    have : IsDominant (m ≫ pullback.fst _ _ ≫ (W a).ι) := e ▸ hd
    have : IsDominant m := .of_comp_of_isOpenImmersion m (pullback.fst _ _ ≫ (W a).ι)
    have : IsReduced (pullback (W a).ι (W b).ι) := isReduced_of_isOpenImmersion (pullback.fst _ _ ≫ (W a).ι)
    refine ext_of_isDominant_of_isSeparated s (specZIsTerminal.hom_ext _ _) m ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hξ _ _ (hx a), hξ _ _ (hx b)]
  have he : ∀ a, (W a).ι ≫ 𝒰.glueMorphisms h hc = h a := fun a => 𝒰.ι_glueMorphisms h hc a
  let a := gp (IsLocalRing.closedPoint L)
  refine ⟨𝒰.glueMorphisms h hc, ?_⟩
  change gp ≫ _ = _
  rw [← hx a, Category.assoc, he, hξ _ _ (hx _)]
end CoverDenseAlt.PtExt
