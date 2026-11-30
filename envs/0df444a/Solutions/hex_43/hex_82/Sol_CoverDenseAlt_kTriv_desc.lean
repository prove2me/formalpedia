-- Prove2me | solution 1 for CoverDenseAlt.kTriv_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:28.046295+00:00
-- url     : https://prove2.me/submissions/42e5b827-65d2-4823-bca0-fa29ec673b27

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_a2.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsSecOfFlatPull
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f2.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IsPrincipalIffOfBaseChange
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_bb.hex_18.Thm_GlobalTheory_memKL_iff_of_kTriv
import Theorems.hex_55.hex_c2.Thm_GlobalTheory_memKL_of_push
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution {S S' : Scheme.{0}} {f : S' ⟶ S} [Flat f] [Surjective f] {A : Over S} {A' : Over S'} [GrpObj A]
    [GrpObj A'] {φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left} (h : IsGrpPullback A' A f φ) (hL : L.IsLB)
    (hL' : L'.IsLB) (hw : LBIso L' (L.pull φ)) (hK : Out.KTriv A' L') : Out.KTriv A L := by
  intro R _ t x hx
  let T' : Over S' := Over.mk (pullback.snd t f)
  let u : Over.mk (T'.hom ≫ f) ⟶ Over.mk t := Over.homMk (pullback.fst t f) pullback.condition
  have sq : (pullback.fst t f ≫ x.left) ≫ A.hom = pullback.snd t f ≫ f := by
    rw [Category.assoc, Over.w x]; exact pullback.condition
  let x' : T' ⟶ A' := Over.homMk (h.1.lift _ _ sq) (h.1.lift_snd _ _ _)
  have e : pushPt h.1.w x' = u ≫ x := Over.OverMorphism.ext (h.1.lift_fst _ _ _)
  have m : GlobalTheory.MemKL A' L' x' := GlobalTheory.memKL_of_push h hL hL' hw x' (by rw [e]; exact GlobalTheory.MemKL.comp (A := A) (L := L) (x := x) hx u)
  obtain ⟨z, hz⟩ := (GlobalTheory.memKL_iff_of_kTriv hL' hK x').1 m
  have hx' : x' = 1 := by rw [← hz, toUnit_unique z (toUnit _)]; rfl
  have e₁ : u ≫ x = u ≫ (toUnit _ ≫ η[A]) := by
    rw [← e, hx', ← Category.assoc, comp_toUnit]
    exact map_one (pushHom h T')
  have : Epi (pullback.fst t f) := Flat.epi_of_flat_of_surjective _
  exact Over.OverMorphism.ext ((cancel_epi (pullback.fst t f)).1 (congrArg (fun q => q.left) e₁))
end CoverDenseAlt
