-- Prove2me | solution 1 for ModelDimension.Tan.sc_epsHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:28:32.280504+00:00
-- url     : https://prove2.me/submissions/53d290fb-26be-4292-b580-995ad4ce87b4

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
import Theorems.hex_32.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_dualMap_epsMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]
namespace ModelDimension.Tan
theorem _root_.solution (ψ : R →+* F) (z : Spec (CommRingCat.of R) ⟶ X) (x : Spec (CommRingCat.of F) ⟶ X)
    (hx : Spec.map (CommRingCat.ofHom ψ) ≫ z = x) (c : R) :
    sc x (ψ c) ≫ LieCarrier.epsHom ψ z x hx = LieCarrier.epsHom ψ z x hx ≫ sc z c := by
  refine Over.OverMorphism.ext ?_
  change Spec.map (CommRingCat.ofHom (epsMul (ψ c))) ≫ Spec.map (CommRingCat.ofHom (dualMap ψ)) =
    Spec.map (CommRingCat.ofHom (dualMap ψ)) ≫ Spec.map (CommRingCat.ofHom (epsMul c))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    LieCarrier.dualMap_epsMul]
end ModelDimension.Tan
