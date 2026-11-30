-- Prove2me | solution 1 for GlobalTheory.OntoFinite.isFinite_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:34.017313+00:00
-- url     : https://prove2.me/submissions/453f17e5-fe82-40da-8710-848376449e88

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_c5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyQuasiFiniteOfIsPullbackSurjective
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocallyQuasiFiniteOfQuasiFiniteAt
import Theorems.hex_d6.hex_a4.Thm_GlobalTheory_OntoFinite_quasiFiniteAt_genericPoint
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_OntoFinite_locallyQuasiFinite_of_quasiFiniteAt
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_75.hex_df.Thm_GlobalTheory_Unif_locallyQuasiFinite_of_isPullback_surjective
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.OntoFinite
namespace GlobalTheory.OntoFinite
theorem _root_.solution {K : Type} [Field K] {A B : Over (Sp K)} [GrpObj A] [GrpObj B]
    (hA : IsAbelianScheme A) (hB : IsAbelianScheme B) {g : ℕ} (dA : SmoothOfRelativeDimension g A.hom)
    (dB : SmoothOfRelativeDimension g B.hom) (f : A ⟶ B) [IsMonHom f] [Surjective f.left] : IsFinite f.left := by
  have := hA.proper
  have := hB.proper
  have : IsProper (f.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : IsProper f.left := .of_comp _ B.hom
  let t : Sp (AlgebraicClosure K) ⟶ Sp K := spMap (algebraMap K (AlgebraicClosure K))
  have gA := isGrpPullback_pullback A t
  have gB := isGrpPullback_pullback B t
  have hA' := PolPull.isAbelianScheme_of_isGrpPullback hA gA
  have hB' := PolPull.isAbelianScheme_of_isGrpPullback hB gB
  let f' := (Over.pullback t).map f
  have sq : IsPullback (pullback.fst A.hom t) f'.left f.left (pullback.fst B.hom t) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm gB.1
    rw [Over.w, Over.w]
    exact gA.1
  have : Surjective f'.left := MorphismProperty.of_isPullback (P := @Surjective) sq ‹_›
  have : IsProper f'.left := MorphismProperty.of_isPullback (P := @IsProper) sq ‹_›
  have : Surjective t := ⟨fun y => ⟨IsLocalRing.closedPoint _, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have : Surjective (pullback.fst B.hom t) := inferInstance
  have iA := forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ _ hA'.smooth hA'.geomConnected
  have iB := forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ _ hB'.smooth hB'.geomConnected
  have : IsIntegral ((Over.pullback t).obj A).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback t).obj A).hom
  have : IsIntegral ((Over.pullback t).obj B).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback t).obj B).hom
  have := hA'.proper
  have hq := quasiFiniteAt_genericPoint ((Over.pullback t).obj B).hom f'.left g
    (by rw [Over.w]; exact (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback gA.1 dA)
    ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback gB.1 dB)
  have : LocallyQuasiFinite f.left := Unif.locallyQuasiFinite_of_isPullback_surjective _ _ _ _ _ _ _ _ sq ‹_›
    inferInstance inferInstance (locallyQuasiFinite_of_quasiFiniteAt f' _ hq)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _
end GlobalTheory.OntoFinite
