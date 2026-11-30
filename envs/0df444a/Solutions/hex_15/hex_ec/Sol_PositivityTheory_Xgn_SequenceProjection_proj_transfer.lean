-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceProjection.proj_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:32:05.11797+00:00
-- url     : https://prove2.me/submissions/6793f277-5117-4395-8dab-f3c4904c7f2e

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
  {V : Type} [AddCommGroup V] [Module Ω V] [Module R V] [IsScalarTower R Ω V]
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
namespace PositivityTheory.Xgn.SequenceProjection
theorem _root_.solution {R M Rp Mp : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing Rp] [Algebra R Rp]
    [AddCommGroup Mp] [Module R Mp] [Module Rp Mp] [IsScalarTower R Rp Mp] (S : Submonoid R) [IsLocalization S Rp]
    (f : M →ₗ[R] Mp) [IsLocalizedModule S f] (h : Module.Projective Rp Mp) :
    Module.Projective (Localization S) (LocalizedModule S M) := by
  letI : Algebra Rp (Localization S) := (IsLocalization.algEquiv S Rp (Localization S)).toRingHom.toAlgebra
  haveI : IsScalarTower R Rp (Localization S) :=
    IsScalarTower.of_algebraMap_eq fun r => ((IsLocalization.algEquiv S Rp (Localization S)).commutes r).symm
  letI : Module (Localization S) Mp := Module.compHom Mp (IsLocalization.algEquiv S Rp (Localization S)).symm.toRingHom
  haveI : IsScalarTower R (Localization S) Mp := IsScalarTower.of_algebraMap_smul fun r x => by
    change (IsLocalization.algEquiv S Rp (Localization S)).symm (algebraMap R _ r) • x = r • x
    rw [AlgEquiv.commutes, algebraMap_smul]
  haveI : Module.Projective (Localization S) Mp :=
    Module.Projective.of_equiv (M := Mp) (R := Rp) (σ := (IsLocalization.algEquiv S Rp (Localization S)).toRingEquiv)
      { __ := AddEquiv.refl Mp
        map_smul' := fun r x => by
          change r • x = (IsLocalization.algEquiv S Rp (Localization S)).symm
            (IsLocalization.algEquiv S Rp (Localization S) r) • x
          rw [AlgEquiv.symm_apply_apply] }
  exact Module.Projective.of_equiv
    ((IsLocalizedModule.iso S f).symm.extendScalarsOfIsLocalization S (Localization S))
end PositivityTheory.Xgn.SequenceProjection
