-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.app_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:26.43353+00:00
-- url     : https://prove2.me/submissions/d5ddb981-aa05-4232-b180-bd9f83de30a3

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {Y Z : Scheme.{0}} (π : Y ⟶ Z) {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution {U V : Z.Opens} (h : U ≤ V) (a : Γ(Z, V)) :
    (Y.presheaf.map (homOfLE (π.preimage_mono h)).op).hom ((π.app V).hom a) =
      (π.app U).hom ((Z.presheaf.map (homOfLE h).op).hom a) :=
  (congrArg (fun q => q.hom a) (π.naturality (homOfLE h).op)).symm
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
